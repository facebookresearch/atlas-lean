/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CountingCookLevin.Parsimony
public import CSLibExt.Computability.Complexity.CountingCookLevin.Poly
public import CSLibExt.Computability.Complexity.CookLevin.Hardness
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.Classes

/-!
# Counting Cook–Levin: a parsimonious reduction from every #P function to dense CNF formulas

For every function $g$ in $\#\mathsf{P}$ there is a polynomial-time map sending a bit string $x$
to the dense encoding of a nonempty CNF formula $\varphi_x$ whose clauses all have the same length
$V_x$ and which has exactly $g(x)$ satisfying assignments over $V_x$ variables
(`exists_parsimonious_red`).

The formula is the Cook–Levin tableau formula of the verifier of $g$ (`CookLevin.Hardness.red`)
followed by the uniqueness clauses (`extra`): its satisfying assignments are the one-hot images of
the accepting runs on full-length certificates (`satCount_phiC`), and certificates of the tableau
are the certificates of $g$ written with one input symbol per bit.
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin

open MetaMathlibExt ComplexityTheory Cslib.Complexity.DenseSAT Cslib.Complexity.CookLevin
  Cslib.Complexity.CookLevin.Situation Cslib.Complexity.CookLevin.Assembly
  Cslib.Complexity.CookLevin.Precompute Cslib.Complexity.CookLevin.Hardness _root_.Turing

section Ver

variable {fv : List Bool × List Bool → Bool}
  (V : TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) fv)

/-- **Generator parameters of a verifier.** For a polynomial-time verifier $V$ and a polynomial
$p$, the parameters made of the layout, the number of (label, state) codes and the index of the
input stack of the tableau encoding of $V$, the polynomial $p$, the constants $c$, $e$ of the time
bound $(m + c)^e$ of $V$ and the window depth of $V$. -/
noncomputable def genPar (p : Polynomial ℕ) : Gen.Par :=
  ⟨(vE V).layout, (vE V).A0, (vE V).kc V.tm.k₀, p, vc V, ve V, depth V.tm⟩

/-- **The counting reduction.** For a polynomial-time verifier $V$ and a polynomial $p$, the map
sending $x$ to the dense encoding of the Cook–Levin tableau formula of $V$ for $x$ followed by the
uniqueness clauses for the input length $|x|$. -/
noncomputable def countRed (p : Polynomial ℕ) (x : List Bool) : List Bool :=
  red V p x ++ encodeCNF (Gen.extraOf (genPar V p) x.length)

theorem isPolyTime_countRed (p : Polynomial ℕ) : IsPolyTime (countRed V p) :=
  PolynomialEncoding.StreamScan.polyAppend (isPolyTime_red V p)
    (Gen.isPolyTime_extraOf (genPar V p) (Nat.le_add_right _ _) ((vE V).kc_lt _) (vE V).g_pos)

/-- **Tableau input prefix.** For a bit string $x$, the list of the input symbols of $V$ for the
bits of $x$, in order, followed by the separator symbol. -/
noncomputable def xsOf (x : List Bool) : List (V.tm.Γ V.tm.k₀) :=
  (x.map veqv.invFun).map (vι V) ++ [vsep V]

theorem vY_injective : Function.Injective (vY V) := fun a b h => by
  have := V.inputAlphabet.symm.injective h
  simpa using this

theorem ofFn_getD {L : List Bool} {k : ℕ} (h : L.length = k) :
    List.ofFn (fun i : Fin k => L.getD i false) = L := by
  apply List.ext_getElem
  · simp [h]
  · intro j h1 h2
    rw [List.getElem_ofFn]
    simp [List.getElem?_eq_getElem h2]

theorem countRed_spec {R : List Bool × List Bool → Bool} (hfv : ∀ q, fv q = R q)
    (p : Polynomial ℕ) (x : List Bool) :
    ∃ (φ : CNF) (Vn : ℕ), countRed V p x = encodeCNF φ ∧ φ ≠ [] ∧ (∀ c ∈ φ, c.length = Vn) ∧
      satCount Vn φ = Set.ncard {w : Fin (p.eval x.length) → Bool | R (x, List.ofFn w) = true} := by
  have hxl : (xsOf V x).length = x.length + 1 := by
    simp only [xsOf, List.length_append, List.length_map, List.length_singleton]
  have hxm : (xsOf V x).length ≤ mOf p x.length := by rw [hxl, mOf]; omega
  have hdH := depth_le_capH V.tm (mOf p x.length) (TOf p (vc V) (ve V) x.length)
  have hmH : mOf p x.length < capH (mOf p x.length) (TOf p (vc V) (ve V) x.length)
      (depth V.tm) := by unfold capH; omega
  have hred : red V p x = encodeCNF (Phi (vE V) (xsOf V x) (vYs V) (vacc V) (mOf p x.length)
      (TOf p (vc V) (ve V) x.length)) := by
    change encodeCNF (Phi (vE V) ((x.map veqv.invFun).map (vι V) ++ [vsep V]) (vYs V) (vacc V)
      (mOf p (x.map veqv.invFun).length) (TOf p (vc V) (ve V) (x.map veqv.invFun).length)) = _
    rw [List.length_map]
    rfl
  refine ⟨phiC (vE V) (xsOf V x) (vYs V) (vacc V) (mOf p x.length) (TOf p (vc V) (ve V) x.length),
    (vE V).layout.numVars (TOf p (vc V) (ve V) x.length)
      (capH (mOf p x.length) (TOf p (vc V) (ve V) x.length) (depth V.tm)), ?_, ?_, ?_, ?_⟩
  · rw [countRed, hred, phiC, Gen.encodeCNF_append, hxl,
      show mOf p x.length - (x.length + 1) = p.eval x.length by unfold mOf; omega]
    rfl
  · refine List.ne_nil_of_mem (a := Family.denseClause ((vE V).layout.numVars
      (TOf p (vc V) (ve V) x.length)
      (capH (mOf p x.length) (TOf p (vc V) (ve V) x.length) (depth V.tm)))
      [((vE V).layout.xIdx (capH (mOf p x.length) (TOf p (vc V) (ve V) x.length) (depth V.tm))
        (TOf p (vc V) (ve V) x.length) 0, decide (0 = (vE V).acode))]) ?_
    have h2 := (vE V).A0_two
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩)))
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · have hok : ∀ φ : CNF, FamOK ((vE V).layout.numVars (TOf p (vc V) (ve V) x.length)
          (capH (mOf p x.length) (TOf p (vc V) (ve V) x.length) (depth V.tm))) φ →
          c ∈ φ → c.length = (vE V).layout.numVars (TOf p (vc V) (ve V) x.length)
            (capH (mOf p x.length) (TOf p (vc V) (ve V) x.length) (depth V.tm)) := by
        intro φ h hcφ
        obtain ⟨ls, rfl, -⟩ := h c hcφ
        exact denseClause_length _ _
      simp only [Phi, List.mem_append] at hc
      rcases hc with hc | hc | hc | hc | hc
      · exact hok _ ((vE V).acc_ok (by omega)) hc
      · exact hok _ ((vE V).shift_pos hdH).ok hc
      · exact hok _ ((vE V).sdef_pos hdH).ok hc
      · exact hok _ ((vE V).upd_pos hdH).ok hc
      · exact hok _ ((vE V).init_pos hxm hmH).ok hc
    · exact extra_length _ _ _ _ _ _ _ c hc
  · rw [satCount_phiC (vE V) hxm (encX_acc _ _)]
    have hacc : ∀ y : List Bool, x.length + 1 + y.length ≤ mOf p x.length →
        (Accepts V.tm (runI V.tm (initList V.tm (xsOf V x ++ y.map (vY V)))
          (TOf p (vc V) (ve V) x.length)) (vacc V) ↔ R (x, y) = true) := by
      intro y hy
      have hT : V.time.eval (x.length + 1 + y.length) ≤ TOf p (vc V) (ve V) x.length :=
        (TM2Composition.eval_mono _ hy).trans (v_time V _)
      rw [xsOf, v_run V x y hT, accepts_haltList, ← hfv]
      simp [vacc]
    symm
    refine Set.ncard_congr (fun w _ => (List.ofFn w).map (vY V)) ?_ ?_ ?_
    · intro w hw
      have hl : x.length + 1 + (List.ofFn w).length ≤ mOf p x.length := by
        rw [List.length_ofFn, mOf]
      refine ⟨fun z hz => ?_, ?_, (hacc _ hl).2 hw⟩
      · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz
        exact List.mem_map.2 ⟨g, Finset.mem_toList.2 (Finset.mem_univ g), rfl⟩
      · simp [hxl, mOf]
    · intro w w' _ _ h
      exact List.ofFn_injective ((List.map_injective_iff.2 (vY_injective V)) h)
    · rintro y ⟨hY, hl, hA⟩
      obtain ⟨y0, rfl⟩ := pull (vY V) _ y hY
      have hy0 : y0.length = p.eval x.length := by
        simp only [List.length_append, List.length_map, hxl, mOf] at hl; omega
      refine ⟨fun i => y0.getD i false, ?_, ?_⟩
      · change R (x, List.ofFn fun i => y0.getD i false) = true
        rw [ofFn_getD hy0]
        exact (hacc y0 (by rw [hy0, mOf])).1 hA
      · rw [ofFn_getD hy0]

end Ver

/-- **Counting Cook–Levin, parsimoniously.** For every function $g$ in $\#\mathsf{P}$ there is a
polynomial-time computable map $r$ on bit strings such that for every bit string $x$ there are a
dense CNF formula $\varphi$ and a natural number $V$ with $r(x)$ the dense encoding of $\varphi$,
$\varphi$ nonempty, every clause of $\varphi$ of length $V$, and exactly $g(x)$ assignments
$\{0, \dots, V - 1\} \to \{\mathrm{true}, \mathrm{false}\}$ satisfying $\varphi$. -/
theorem exists_parsimonious_red (g : List Bool → ℕ) (hg : g ∈ Cslib.Complexity.Classes.SharpP) :
    ∃ red : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime red ∧
      ∀ x, ∃ (φ : Cslib.Complexity.DenseSAT.CNF) (V : ℕ),
        red x = Cslib.Complexity.DenseSAT.encodeCNF φ ∧ φ ≠ [] ∧ (∀ c ∈ φ, c.length = V) ∧
          satCount V φ = g x := by
  obtain ⟨p, R, ⟨V₀⟩, hR⟩ := hg
  let Vm : TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable ToCanonical.computable V₀
  refine ⟨countRed Vm p, isPolyTime_countRed Vm p, fun x => ?_⟩
  obtain ⟨φ, n, h1, h2, h3, h4⟩ := countRed_spec Vm (R := R) (fun _ => rfl) p x
  exact ⟨φ, n, h1, h2, h3, h4.trans (hR x).symm⟩

end Cslib.Complexity.CountingCookLevin
