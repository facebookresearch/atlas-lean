/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead

@[expose] public section

/-!
# Theorem 3 from a bit string

The procedures of `SerialRead` take a parsed instance and its declared dimensions. Here the
input is a single bit string in a concrete self-delimiting code (`Encoding`):

`encodeInstance I n m = 1ⁿ0 1ᵐ0 · rows of u · rows of g · prior · threshold`,

with every rational coded by `encQ`. The decoder `decodeT` reads the dimensions from the
unary header, reads exactly `n + 1` rows of exactly `m + 1` entries for each table and
`n + 1` prior entries, rejects zero denominators, and requires the whole string to be consumed.
It validates its input:

* `decodeT_encode`: every well-formed instance in its declared shape is decoded back;
* `decodeT_sound`: whatever is accepted is the code of a well-formed instance in the shape its
  header declares;
* `decodeT_time_le`: at most `|w| + 2` ticks on every string `w`.

In the declared shape, the structural size `S = inputBits` and the code length `|w|` satisfy
`S ≤ |w| ≤ 8 S` (`inputBits_le_length`, `length_le_inputBits`). Outside the declared shape
either inequality can fail: empty table rows add to `S` but emit no bits, and increasing a
declared dimension alone lengthens the header. Neither inequality characterizes the shape.

`decideBitsT` decodes and then runs `serialDecideT`, answering `false` on a string that is not
a code. On every string `w` it answers `true` exactly when `w` is the code of well-formed data in
the shape its header declares and `samdDecideG` of those data is `true`
(`decideBitsT_eq_true_iff`). The decoder checks the shape and denominators, not the signs or sum
of the prior weights. With nonnegative weights, `samdDecideG_eq_true_iff` identifies this test
with the generalized-welfare promise and the existence of a nonmanipulable mechanism reaching
the weighted threshold. When the weights also sum to one, this is an expected-welfare threshold.
The decision takes at most `3001 (|w| + 2)^5` ticks
(`decideBitsT_time_le`). `mechanismBitsT` emits the mechanism (`outCode`) within
`201 (|w| + 2)^4` ticks.

The ticks are those of `Encoding` and `SerialRead`, under the charges stated there; this is not
a step count of a Turing machine.
-/

namespace CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits

open Cslib.Algorithms.Lean
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead

/-- Code of an instance with `n + 1` types and `m + 1` outcomes. -/
def encodeInstance (I : SInstance) (n m : ℕ) : List Bool :=
  encUnary n ++ encUnary m ++ encRows I.u ++ encRows I.g ++ encQs I.prior ++ encQ I.threshold

/-- Decode the tables, prior and threshold for declared dimensions. -/
def decBodyT (n m : ℕ) : Dec SInstance :=
  seqT (decRowsT (n + 1) (m + 1)) fun u => seqT (decRowsT (n + 1) (m + 1)) fun g =>
    seqT (decQsT (n + 1)) fun p => seqT decQT fun t => retD ⟨u, g, p, t⟩

/-- Decode the header, then the body. -/
def decAllT : Dec (SInstance × ℕ × ℕ) :=
  seqT decUnaryT fun n => seqT decUnaryT fun m => seqT (decBodyT n m) fun I => retD (I, n, m)

/-- The validating decoder: the whole string must be consumed. -/
def decodeT (w : List Bool) : TimeM ℕ (Option (SInstance × ℕ × ℕ)) := do
  let r ← decAllT w
  TimeM.tick 1
  pure (r.bind fun p => if p.2 = [] then some p.1 else none)

theorem decBodyT_consumes (n m : ℕ) : Consumes (decBodyT n m) :=
  seqT_consumes (decRowsT_consumes _ _) fun _ => seqT_consumes (decRowsT_consumes _ _) fun _ =>
    seqT_consumes (decQsT_consumes _) fun _ => seqT_consumes decQT_consumes fun _ =>
      retD_consumes _

theorem decAllT_consumes : Consumes decAllT :=
  seqT_consumes decUnaryT_consumes fun _ => seqT_consumes decUnaryT_consumes fun _ =>
    seqT_consumes (decBodyT_consumes _ _) fun _ => retD_consumes _

/-- **Linear decoding.** On every string `w` the decoder takes at most `|w| + 2` ticks. -/
theorem decodeT_time_le (w : List Bool) : (decodeT w).time ≤ w.length + 2 := by
  have := (decAllT_consumes w).1
  simp only [decodeT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  omega

variable {I : SInstance} {n m : ℕ}

theorem decBodyT_enc (hS : I.Shape n m) (hW : I.WellFormed) (rest : List Bool) :
    (decBodyT n m (encRows I.u ++ (encRows I.g ++ (encQs I.prior ++ (encQ I.threshold ++
      rest))))).ret = some (I, rest) := by
  obtain ⟨hul, hgl, hpl, hur, hgr⟩ := hS
  obtain ⟨hup, hgp, hpp, htp⟩ := hW
  have hu := decRowsT_enc (m + 1) I.u hur hup
    (encRows I.g ++ (encQs I.prior ++ (encQ I.threshold ++ rest)))
  have hg := decRowsT_enc (m + 1) I.g hgr hgp (encQs I.prior ++ (encQ I.threshold ++ rest))
  have hp := decQsT_enc I.prior hpp (encQ I.threshold ++ rest)
  rw [hul] at hu
  rw [hgl] at hg
  rw [hpl] at hp
  rw [decBodyT, seqT_ret_of hu, seqT_ret_of hg, seqT_ret_of hp,
    seqT_ret_of (decQT_enc I.threshold htp rest)]
  simp [retD]

/-- **Completeness.** A well-formed instance in its declared shape is decoded back. -/
theorem decodeT_encode (hS : I.Shape n m) (hW : I.WellFormed) :
    (decodeT (encodeInstance I n m)).ret = some (I, n, m) := by
  have e : encodeInstance I n m = encUnary n ++ (encUnary m ++ (encRows I.u ++ (encRows I.g ++
      (encQs I.prior ++ (encQ I.threshold ++ []))))) := by
    simp [encodeInstance]
  simp only [decodeT, TimeM.ret_bind, TimeM.ret_pure]
  rw [e, decAllT, seqT_ret_of (decUnaryT_enc n _), seqT_ret_of (decUnaryT_enc m _),
    seqT_ret_of (decBodyT_enc hS hW [])]
  simp [retD]

theorem decAllT_sound {w : List Bool} {x : SInstance × ℕ × ℕ} {rest : List Bool}
    (h : (decAllT w).ret = some (x, rest)) :
    w = encodeInstance x.1 x.2.1 x.2.2 ++ rest ∧ x.1.Shape x.2.1 x.2.2 ∧ x.1.WellFormed := by
  obtain ⟨n, w1, h1, h⟩ := seqT_ret_some h
  obtain ⟨m, w2, h2, h⟩ := seqT_ret_some h
  obtain ⟨J, w3, h3, h⟩ := seqT_ret_some h
  have := retD_ret_some h
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  obtain ⟨u, wu, hu, h3⟩ := seqT_ret_some h3
  obtain ⟨g, wg, hg, h3⟩ := seqT_ret_some h3
  obtain ⟨p, wp, hp, h3⟩ := seqT_ret_some h3
  obtain ⟨t, wt, ht, h3⟩ := seqT_ret_some h3
  have := retD_ret_some h3
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  obtain ⟨e1, -⟩ := decUnaryT_sound _ _ _ h1
  obtain ⟨e2, -⟩ := decUnaryT_sound _ _ _ h2
  obtain ⟨eu, lu, ru, pu⟩ := decRowsT_sound (m + 1) (n + 1) hu
  obtain ⟨eg, lg, rg, pg⟩ := decRowsT_sound (m + 1) (n + 1) hg
  obtain ⟨ep, lp, pp⟩ := decQsT_sound (n + 1) hp
  obtain ⟨et, pt⟩ := decQT_sound ht
  refine ⟨?_, ⟨lu, lg, lp, ru, rg⟩, ⟨pu, pg, pp, pt⟩⟩
  rw [e1, e2, eu, eg, ep, et]
  simp [encodeInstance]

/-- **Soundness.** Whatever the decoder accepts is the code of a well-formed instance in the
shape its header declares. -/
theorem decodeT_sound {w : List Bool} {x : SInstance × ℕ × ℕ} (h : (decodeT w).ret = some x) :
    w = encodeInstance x.1 x.2.1 x.2.2 ∧ x.1.Shape x.2.1 x.2.2 ∧ x.1.WellFormed := by
  simp only [decodeT, TimeM.ret_bind, TimeM.ret_pure] at h
  cases hr : (decAllT w).ret with
  | none => simp [hr] at h
  | some p =>
    rw [hr] at h
    simp only [Option.bind_some] at h
    split_ifs at h with he
    simp only [Option.some.injEq] at h
    subst h
    have := decAllT_sound (x := p.1) (rest := p.2) (by rw [hr])
    rw [he, List.append_nil] at this
    exact this

/-- The code is injective on well-formed instances in their declared shapes, dimensions
included. -/
theorem encodeInstance_injective {I J : SInstance} {n m n' m' : ℕ} (hI : I.Shape n m)
    (hIw : I.WellFormed) (hJ : J.Shape n' m') (hJw : J.WellFormed)
    (h : encodeInstance I n m = encodeInstance J n' m') : I = J ∧ n = n' ∧ m = m' := by
  have hd := decodeT_encode hI hIw
  rw [h, decodeT_encode hJ hJw] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.symm⟩

/-! ### Size of the code -/

theorem dims_le_inputBits (hS : I.Shape n m) : n + 1 ≤ I.inputBits ∧ m + 1 ≤ I.inputBits := by
  obtain ⟨-, hgl, hpl, -, hgr⟩ := hS
  constructor
  · have := length_le_listBits I.prior
    rw [SInstance.inputBits]; omega
  · obtain ⟨r, t, hrt⟩ : ∃ r t, I.g = r :: t := by
      cases hI : I.g with
      | nil => rw [hI] at hgl; simp at hgl
      | cons r t => exact ⟨r, t, rfl⟩
    have hr := hgr r (by rw [hrt]; simp)
    have := length_le_listBits r
    have : tableBits I.g = listBits r + 1 + tableBits t := by rw [hrt, tableBits_cons]
    rw [SInstance.inputBits]; omega

/-- In the declared shape, the structural size is at most the code length. Off the shape this
can fail: empty utility rows beyond the declared count raise `inputBits` but emit no bits. -/
theorem inputBits_le_length (hS : I.Shape n m) :
    I.inputBits ≤ (encodeInstance I n m).length := by
  obtain ⟨-, -, -, hur, hgr⟩ := hS
  have hu := tableBits_le_encRows I.u fun r hr => by rw [hur r hr]; omega
  have hg := tableBits_le_encRows I.g fun r hr => by rw [hgr r hr]; omega
  have hp := listBits_le_encQs I.prior
  have ht := encQ_length I.threshold
  simp only [SInstance.inputBits, encodeInstance, List.length_append, encUnary_length]
  omega

/-- In the declared shape, the code length is at most eight times the structural size. Off the
shape this can fail: a larger declared dimension lengthens the unary header alone. -/
theorem length_le_inputBits (hS : I.Shape n m) :
    (encodeInstance I n m).length ≤ 8 * I.inputBits := by
  obtain ⟨hn, hm⟩ := dims_le_inputBits hS
  have hu := encRows_le I.u
  have hg := encRows_le I.g
  have hp := encQs_le I.prior
  have ht := encQ_length I.threshold
  have : 1 ≤ bitsQ I.threshold := by unfold bitsQ; omega
  simp only [SInstance.inputBits] at hn hm ⊢
  simp only [encodeInstance, List.length_append, encUnary_length]
  omega

/-! ### The decision from a bit string -/

/-- Decode, then decide; a string that is not a code is rejected. -/
def decideBitsT (w : List Bool) : TimeM ℕ Bool := do
  let r ← decodeT w
  match r with
  | none => pure false
  | some x => serialDecideT x.1 x.2.1 x.2.2

theorem decideBitsT_encode (hS : I.Shape n m) (hW : I.WellFormed) :
    (decideBitsT (encodeInstance I n m)).ret = samdDecideG (I.toGInstance n m) 0 := by
  simp only [decideBitsT, TimeM.ret_bind, decodeT_encode hS hW]
  exact serialDecideT_ret hW

/-- **Decision correctness on every string.** The answer is `true` exactly when `w` is the code
of an instance with positive denominators in the shape `n`, `m` its header declares, for which
`samdDecideG` is `true`. -/
theorem decideBitsT_eq_true_iff (w : List Bool) :
    (decideBitsT w).ret = true ↔ ∃ I n m, w = encodeInstance I n m ∧ I.Shape n m ∧
      I.WellFormed ∧ samdDecideG (I.toGInstance n m) 0 = true := by
  constructor
  · intro h
    simp only [decideBitsT, TimeM.ret_bind] at h
    cases hr : (decodeT w).ret with
    | none => simp [hr] at h
    | some x =>
      rw [hr] at h
      obtain ⟨e, hS, hW⟩ := decodeT_sound hr
      exact ⟨x.1, x.2.1, x.2.2, e, hS, hW, by rw [← serialDecideT_ret hW]; exact h⟩
  · rintro ⟨I, n, m, rfl, hS, hW, h⟩
    rw [decideBitsT_encode hS hW]
    exact h

/-- **Cost on every string.** On every string `w`, accepted or not, the decision takes at most
`3001 (|w| + 2)^5` ticks. -/
theorem decideBitsT_time_le (w : List Bool) :
    (decideBitsT w).time ≤ 3001 * (w.length + 2) ^ 5 := by
  have hd := decodeT_time_le w
  have hp : w.length + 2 ≤ (w.length + 2) ^ 5 := by
    calc w.length + 2 = (w.length + 2) ^ 1 := (pow_one _).symm
      _ ≤ (w.length + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [decideBitsT, TimeM.time_bind]
  cases hr : (decodeT w).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    omega
  | some x =>
    obtain ⟨e, hS, -⟩ := decodeT_sound hr
    have hs := serialDecideT_time_le x.1 hS
    have hle : x.1.inputBits + 2 ≤ w.length + 2 := by
      have := inputBits_le_length hS
      rw [e]; omega
    have hmono : (x.1.inputBits + 2) ^ 5 ≤ (w.length + 2) ^ 5 := Nat.pow_le_pow_left hle 5
    simp only
    omega

/-! ### The mechanism from a bit string -/

/-- Decode, then emit the mechanism; `none` on a string that is not a code. -/
def mechanismBitsT (w : List Bool) : TimeM ℕ (Option (List Bool)) := do
  let r ← decodeT w
  match r with
  | none => pure none
  | some x => do
    let o ← serialMechanismT x.1 x.2.1 x.2.2
    pure (some o)

theorem mechanismBitsT_encode (hS : I.Shape n m) (hW : I.WellFormed) :
    (mechanismBitsT (encodeInstance I n m)).ret = some (serialMechanismT I n m).ret := by
  simp [mechanismBitsT, decodeT_encode hS hW]

theorem mechanismBitsT_time_le (w : List Bool) :
    (mechanismBitsT w).time ≤ 201 * (w.length + 2) ^ 4 := by
  have hd := decodeT_time_le w
  have hp : w.length + 2 ≤ (w.length + 2) ^ 4 := by
    calc w.length + 2 = (w.length + 2) ^ 1 := (pow_one _).symm
      _ ≤ (w.length + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [mechanismBitsT, TimeM.time_bind]
  cases hr : (decodeT w).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    omega
  | some x =>
    obtain ⟨e, hS, -⟩ := decodeT_sound hr
    have hs := serialMechanismT_time_le x.1 hS
    have hle : x.1.inputBits + 2 ≤ w.length + 2 := by
      have := inputBits_le_length hS
      rw [e]; omega
    have hmono : (x.1.inputBits + 2) ^ 4 ≤ (w.length + 2) ^ 4 := Nat.pow_le_pow_left hle 4
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    omega

end CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits
