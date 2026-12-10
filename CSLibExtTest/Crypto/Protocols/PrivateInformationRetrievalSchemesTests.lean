/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.PrivateInformationRetrievalSchemes
import Cslib.Probability.PMF
import Mathlib.Tactic.FinCases

/-!
# Private information retrieval checks

The private definitions `CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.visible`
and `CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.sharing` give a two-server,
two-entry scheme. A fair random bit masks the requested index in the second query; each
server returns the database, and the retained index selects the requested entry.

The private lemmas `CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.marginal`,
`CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.single_private`, and
`CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.one_private` establish marginal
privacy and apply the proved `1`-privacy equivalence. The private definition
`CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.servers` selects both servers.
The private lemmas `CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.tuple_parity`,
`CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.coalition_parity`, and
`CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes.joint_distance` recover the
index from both queries and compute statistical distance one for distinct indices.
Examples test repeated servers, failure of `2`-privacy, preservation of algorithms,
correctness, both statistical privacy predicates, and six-bit communication.

B. Chor, O. Goldreich, E. Kushilevitz, and M. Sudan, *Private Information Retrieval*,
Journal of the ACM, 1998.
-/

namespace CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes

open Cslib.Crypto.PrivateInformationRetrieval
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv StatisticallyClose)
open scoped Cslib.Probability.PMF NNReal

private def visible (i : Fin 2) (s r : Bool) : Bool :=
  if s then r ^^ decide (i = 1) else r

private noncomputable def sharing :
    UniformScheme 2 Bool Bool Bool (Fin 2 → Bool) Bool (Fin 2) where
  coins := uniformOfFintype Bool
  query i r := (fun s => visible i s r, i)
  answer _ x _ := x
  reconstruct i a := a false i

private theorem marginal (s : Bool) (i : Fin 2) :
    sharing.queryLaw s i = uniformOfFintype Bool := by
  have hinv : Function.Involutive (visible i s) := by
    intro r
    fin_cases i <;> cases s <;> cases r <;> rfl
  exact uniformOfFintype_map_equiv (hinv.toPerm _)

private theorem single_private : sharing.PerfectlyPrivate := by
  intro s i j
  exact (marginal s i).trans (marginal s j).symm

private theorem one_private : sharing.toIndexed.TPrivate 1 :=
  (privateInformationRetrieval sharing.toIndexed sharing).2.1.mpr single_private

example (x : Fin 2 → Bool) (i : Fin 2) (r : Bool) :
    sharing.toIndexed.reconstruct (sharing.toIndexed.query i r).2
      (fun s => sharing.toIndexed.answer s x ((sharing.toIndexed.query i r).1 s)) = x i := by
  have h := privateInformationRetrieval sharing.toIndexed sharing
  exact h.2.2.2.2.2.2.1.mpr (fun _ _ _ => rfl) x i r

example (i : Fin 2) (r : Bool) (x : Fin 2 → Bool) :
    sharing.toIndexed.coins = uniformOfFintype Bool ∧
    sharing.toIndexed.query i r = (fun s => visible i s r, i) ∧
    sharing.toIndexed.answer true x true = x ∧
    sharing.toIndexed.reconstruct i (fun _ => x) = x i := by
  rcases privateInformationRetrieval sharing.toIndexed sharing with
    ⟨_, _, hc, hq, ha, hr, _, _, _, _, _, _⟩
  exact ⟨hc, congrFun (congrFun hq i) r,
    congrFun (congrFun (congrFun ha true) x) true, congrFun (congrFun hr i) (fun _ => x)⟩

example : sharing.toIndexed.PerfectlyPrivate :=
  (privateInformationRetrieval sharing.toIndexed sharing).2.2.2.2.2.2.2.1.mpr single_private

example : sharing.TPrivate 1 := by
  rcases privateInformationRetrieval sharing.toIndexed sharing with
    ⟨_, _, _, _, _, _, _, _, h, _, _, _⟩
  exact (h 1).mp one_private

example (s : Bool) (i j : Fin 2) :
    sharing.toIndexed.tupleLaw (fun _ : Fin 3 => s) i =
      sharing.toIndexed.tupleLaw (fun _ : Fin 3 => s) j := by
  have h := congrArg (PMF.map fun (q : Bool) (_ : Fin 3) => q) (single_private s i j)
  simpa only [UniformScheme.queryLaw, IndexedScheme.tupleLaw, UniformScheme.toIndexed,
    sharing, PMF.map_comp, Function.comp_def] using h

example : sharing.toIndexed.TPrivate 0 := by
  apply ((privateInformationRetrieval sharing.toIndexed sharing).1 0).mpr
  intro f i j
  unfold IndexedScheme.tupleLaw
  congr 1
  funext r m
  exact Fin.elim0 m

private def servers (m : Fin 2) : Bool := decide (m = 1)

private theorem tuple_parity (i : Fin 2) :
    (sharing.toIndexed.tupleLaw servers i).map (fun q => q 0 ^^ q 1) =
      PMF.pure (decide (i = 1)) := by
  rw [IndexedScheme.tupleLaw, PMF.map_comp]
  have hc : (fun r => (sharing.toIndexed.query i r).1 (servers 0) ^^
      (sharing.toIndexed.query i r).1 (servers 1)) = fun _ => decide (i = 1) := by
    funext r
    fin_cases i <;> cases r <;> rfl
  dsimp only [Function.comp_def]
  rw [hc]
  exact PMF.map_const _ _

example : ¬ sharing.toIndexed.TPrivate 2 := by
  intro h
  have ht := (privateInformationRetrieval sharing.toIndexed sharing).1 2 |>.mp h
  have hp := congrArg (PMF.map fun (q : Fin 2 → Bool) => q 0 ^^ q 1) (ht servers 0 1)
  rw [tuple_parity, tuple_parity] at hp
  have hf := congrArg (fun p : PMF Bool => p false) hp
  simp at hf

private theorem coalition_parity (i : Fin 2) :
    (sharing.toIndexed.coalitionLaw Finset.univ i).map
      (fun q => q ⟨false, Finset.mem_univ _⟩ ^^ q ⟨true, Finset.mem_univ _⟩) =
      PMF.pure (decide (i = 1)) := by
  rw [IndexedScheme.coalitionLaw, PMF.map_comp]
  have hc : (fun r => (sharing.toIndexed.query i r).1 false ^^
      (sharing.toIndexed.query i r).1 true) = fun _ => decide (i = 1) := by
    funext r
    fin_cases i <;> cases r <;> rfl
  dsimp only [Function.comp_def]
  rw [hc]
  exact PMF.map_const _ _

private theorem joint_distance :
    dist (sharing.toIndexed.coalitionLaw Finset.univ 0)
      (sharing.toIndexed.coalitionLaw Finset.univ 1) = 1 := by
  have h := Cslib.Probability.PMF.dist_map_le
    (sharing.toIndexed.coalitionLaw Finset.univ 0)
    (sharing.toIndexed.coalitionLaw Finset.univ 1)
    (fun q => q ⟨false, Finset.mem_univ _⟩ ^^ q ⟨true, Finset.mem_univ _⟩)
  rw [coalition_parity, coalition_parity] at h
  have hd : dist (PMF.pure false) (PMF.pure true) = 1 :=
    Cslib.Probability.PMF.dist_eq_one_of_disjoint_support (by simp [PMF.support_pure])
  exact le_antisymm (Cslib.Probability.PMF.dist_le_one _ _) (by simpa [hd] using h)

example : sharing.toIndexed.StatisticallyPrivate 0 := by
  rcases privateInformationRetrieval sharing.toIndexed sharing with
    ⟨_, _, _, _, _, _, _, _, _, hs, _, _⟩
  apply (hs 0).mpr
  intro s i j
  exact (Cslib.Probability.PMF.statisticallyClose_zero_iff _ _).mpr (single_private s i j)

example : sharing.toIndexed.StatisticallyTPrivate 1 0 := by
  rcases privateInformationRetrieval sharing.toIndexed sharing with
    ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩
  apply (hs 1 0).mpr
  intro T hT i j
  exact (Cslib.Probability.PMF.statisticallyClose_zero_iff _ _).mpr (one_private T hT i j)

example : ¬ sharing.toIndexed.StatisticallyTPrivate 2 (1 / 2) := by
  intro h
  have hb := h Finset.univ (by decide) 0 1
  change dist _ _ ≤ ((1 / 2 : ℝ≥0) : ℝ) at hb
  rw [joint_distance] at hb
  norm_num at hb

example : sharing.toIndexed.StatisticallyTPrivate 2 1 := by
  rcases privateInformationRetrieval sharing.toIndexed sharing with
    ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩
  apply (hs 2 1).mpr
  intro T _ i j
  exact Cslib.Probability.PMF.dist_le_one _ _

example : sharing.toIndexed.communication = 6 := by
  rcases privateInformationRetrieval sharing.toIndexed sharing with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩
  rw [hc]
  decide

end CSLibExtTest.Crypto.Protocols.PrivateInformationRetrievalSchemes
