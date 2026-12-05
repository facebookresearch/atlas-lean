/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PolyCert
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Guillera's degree-29 level-2 Russell modular polynomial

Source: J. Guillera, "The fastest series for 1/π due to Ramanujan. Proofs from modular
polynomials", arXiv:1911.03968v13, Section 4 and Appendix I.

`Pprinted` is the polynomial printed in Appendix I, transcribed verbatim, over any commutative
ring. `P` evaluates the same polynomial from its canonical row data `Prows`
(`Prows_canonical`, checked by the kernel), and `P_eq_printed` proves the two agree.

* `P_diag`: the factorization of `P(u, u)` stated in Section 4.
* `branch_second`: every branch `v` through `(u₀, u₀)`, `u₀ = 1/19602`, with
  `P(u, v(u)) = 0` near `u₀` has `v′(u₀) = -1` and `v″(u₀) = 352119040/9801`.
* `RussellJet.first`, `RussellJet.second`: for Russell's form `u² = αβ`, `v² = (1-α)(1-β)`,
  `P(u, v) = 0` through `α(u₀) = α₀`, `β(u₀) = β₀`, the first and second derivatives of `α`
  and `β` at `u₀` are the values stated by Guillera.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Guillera1103.Russell29

open Filter Topology PolyCert

-- Appendix I as rows `(j, [(c, i), …])`: `P = ∑ c u^i v^j`.
def Prows : Rows := [
  (0, [(-1, 0), (15, 1), (-105, 2), (455, 3), (-1365, 4), (3003, 5), (-5005, 6), (6435, 7),
      (-6435, 8), (5005, 9), (-3003, 10), (1365, 11), (-455, 12), (105, 13), (-15, 14), (1, 15)]),
  (1, [(15, 0), (368941806, 1), (549304034965, 2), (94634825344812, 3), (4830887024610855, 4),
      (105608490494850034, 5), (1196071300121674677, 6), (7844529197113035240, 7),
      (31881828039654884597, 8), (83485085314001444082, 9), (143135164756761661287, 10),
      (159561487140115731244, 11), (111337818333508248789, 12), (44151100393296850926, 13),
      (7592191322114338383, 14)]),
  (2, [(-105, 0), (549304034965, 1), (-17548052640024318, 2), (14111349703986483150, 3),
      (-1295519266509406265411, 4), (20439274318981208511135, 5), (-30988952407873752960468, 6),
      (-167490774279805805587756, 7), (-14149343647392627703263, 8), (283824735558969676013571, 9),
      (174695780104364520734642, 10), (-74674720936182298092930, 11),
      (-80115946613390952012885, 12), (-13966622568597353694807, 13)]),
  (3, [(455, 0), (94634825344812, 1), (14111349703986483150, 2), (16061879206164618424444, 3),
      (712650893196916561319241, 4), (3116654341158724299627864, 5), (2819912808713121841341252, 6),
      (1959056070055873652195160, 7), (2841283696852964184955593, 8),
      (-11101813741117032499783812, 9), (-13575976708893635268568626, 10),
      (8651254491779851942902828, 11), (9843439764837190416529735, 12)]),
  (4, [(-1365, 0), (4830887024610855, 1), (-1295519266509406265411, 2),
      (712650893196916561319241, 3), (1924699491602248664685678, 4),
      (-26167312382917423680651674, 5), (-97551625043690470733963622, 6),
      (-5667068077333965779571054, 7), (201075954132759831412608055, 8),
      (175519360241020438387389123, 9), (-49687685907032270183445927, 10),
      (-88050856195217696119713579, 11)]),
  (5, [(3003, 0), (105608490494850034, 1), (20439274318981208511135, 2),
      (3116654341158724299627864, 3), (-26167312382917423680651674, 4),
      (-46531375515452749172936340, 5), (191014637062060944039908838, 6),
      (349154723555304342205053272, 7), (-22578235036725232913012001, 8),
      (7325412196773386395291122, 9), (264881102454684464005109883, 10)]),
  (6, [(-5005, 0), (1196071300121674677, 1), (-30988952407873752960468, 2),
      (2819912808713121841341252, 3), (-97551625043690470733963622, 4),
      (191014637062060944039908838, 5), (120037255935309848803783612, 6),
      (685632655975243084716955860, 7), (912734483936820578936054283, 8),
      (-339110438936155583303166131, 9)]),
  (7, [(6435, 0), (7844529197113035240, 1), (-167490774279805805587756, 2),
      (1959056070055873652195160, 3), (-5667068077333965779571054, 4),
      (349154723555304342205053272, 5), (685632655975243084716955860, 6),
      (-749739327649930298909414424, 7), (327822432596177883480907299, 8)]),
  (8, [(-6435, 0), (31881828039654884597, 1), (-14149343647392627703263, 2),
      (2841283696852964184955593, 3), (201075954132759831412608055, 4),
      (-22578235036725232913012001, 5), (912734483936820578936054283, 6),
      (327822432596177883480907299, 7)]),
  (9, [(5005, 0), (83485085314001444082, 1), (283824735558969676013571, 2),
      (-11101813741117032499783812, 3), (175519360241020438387389123, 4),
      (7325412196773386395291122, 5), (-339110438936155583303166131, 6)]),
  (10, [(-3003, 0), (143135164756761661287, 1), (174695780104364520734642, 2),
      (-13575976708893635268568626, 3), (-49687685907032270183445927, 4),
      (264881102454684464005109883, 5)]),
  (11, [(1365, 0), (159561487140115731244, 1), (-74674720936182298092930, 2),
      (8651254491779851942902828, 3), (-88050856195217696119713579, 4)]),
  (12, [(-455, 0), (111337818333508248789, 1), (-80115946613390952012885, 2),
      (9843439764837190416529735, 3)]),
  (13, [(105, 0), (44151100393296850926, 1), (-13966622568597353694807, 2)]),
  (14, [(-15, 0), (7592191322114338383, 1)]),
  (15, [(1, 0)])]

-- The monomial list of `P`.
def monos : List Mono := flat Prows

theorem Prows_canonical : RowsCanonical Prows := by decide +kernel

/- Guillera's Russell modular polynomial `P(u, v)` for level 2 and degree 29. -/
def P {R : Type*} [CommRing R] (u v : R) : R := evalM monos u v

set_option maxHeartbeats 800000 in -- elaborating the 136-term printed polynomial (~360000)
/- Appendix I of arXiv:1911.03968v13, transcribed verbatim. -/
def Pprinted {R : Type*} [CommRing R] (u v : R) : R :=
  (u^15+v^15) +7592191322114338383*(u^14*v+u*v^14) -13966622568597353694807*(u^13*v^2+u^2*v^13)
    +9843439764837190416529735*(u^12*v^3+u^3*v^12) -88050856195217696119713579*(u^11*v^4+u^4*v^11)
    +264881102454684464005109883*(u^10*v^5+u^5*v^10) -339110438936155583303166131*(u^9*v^6+u^6*v^9)
    +327822432596177883480907299*(u^8*v^7+u^7*v^8) -15*(u^14+v^14)
    +44151100393296850926*(u^13*v+u*v^13) -80115946613390952012885*(u^12*v^2+u^2*v^12)
    +8651254491779851942902828*(u^11*v^3+u^3*v^11) -49687685907032270183445927*(u^10*v^4+u^4*v^10)
    +7325412196773386395291122*(u^9*v^5+u^5*v^9) +912734483936820578936054283*(u^8*v^6+u^6*v^8)
    -749739327649930298909414424*(u^7*v^7) +105*(u^13+v^13) +111337818333508248789*(u^12*v+u*v^12)
    -74674720936182298092930*(u^11*v^2+u^2*v^11) -13575976708893635268568626*(u^10*v^3+u^3*v^10)
    +175519360241020438387389123*(u^9*v^4+u^4*v^9) -22578235036725232913012001*(u^8*v^5+u^5*v^8)
    +685632655975243084716955860*(u^7*v^6+u^6*v^7) -455*(u^12+v^12)
    +159561487140115731244*(u^11*v+u*v^11) +174695780104364520734642*(u^10*v^2+u^2*v^10)
    -11101813741117032499783812*(u^9*v^3+u^3*v^9) +201075954132759831412608055*(u^8*v^4+u^4*v^8)
    +349154723555304342205053272*(u^7*v^5+u^5*v^7) +120037255935309848803783612*(u^6*v^6)
    +1365*(u^11+v^11) +143135164756761661287*(u^10*v+u*v^10)
    +283824735558969676013571*(u^9*v^2+u^2*v^9) +2841283696852964184955593*(u^8*v^3+u^3*v^8)
    -5667068077333965779571054*(u^7*v^4+u^4*v^7) +191014637062060944039908838*(u^6*v^5+u^5*v^6)
    -3003*(u^10+v^10) +83485085314001444082*(u^9*v+u*v^9) -14149343647392627703263*(u^8*v^2+u^2*v^8)
    +1959056070055873652195160*(u^7*v^3+u^3*v^7) -97551625043690470733963622*(u^6*v^4+u^4*v^6)
    -46531375515452749172936340*(u^5*v^5) +5005*(u^9+v^9) +31881828039654884597*(u^8*v+u*v^8)
    -167490774279805805587756*(u^7*v^2+u^2*v^7) +2819912808713121841341252*(u^6*v^3+u^3*v^6)
    -26167312382917423680651674*(u^5*v^4+u^4*v^5) -6435*(u^8+v^8) +7844529197113035240*(u^7*v+u*v^7)
    -30988952407873752960468*(u^6*v^2+u^2*v^6) +3116654341158724299627864*(u^5*v^3+u^3*v^5)
    +1924699491602248664685678*(u^4*v^4) +6435*(u^7+v^7) +1196071300121674677*(u^6*v+u*v^6)
    +20439274318981208511135*(u^5*v^2+u^2*v^5) +712650893196916561319241*(u^4*v^3+u^3*v^4)
    -5005*(u^6+v^6) +105608490494850034*(u^5*v+u*v^5) -1295519266509406265411*(u^4*v^2+u^2*v^4)
    +16061879206164618424444*(u^3*v^3) +3003*(u^5+v^5) +4830887024610855*(u^4*v+u*v^4)
    +14111349703986483150*(u^3*v^2+u^2*v^3) -1365*(u^4+v^4) +94634825344812*(u^3*v+u*v^3)
    -17548052640024318*(u^2*v^2) +455*(u^3+v^3) +549304034965*(u^2*v+u*v^2) -105*(u^2+v^2)
    +368941806*(u*v) +15*(u+v) -1

theorem P_eq_printed {R : Type*} [CommRing R] (u v : R) : P u v = Pprinted u v := by
  simp only [P, monos, flat, Prows, Pprinted, evalM, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/- The diagonal factorization stated in §4. -/
theorem P_diag {R : Type*} [CommRing R] (u : R) :
    P u u = (19602 * u - 1) * (198 * u + 1) ^ 2 * (6 * u + 1) ^ 2 *
      (12996 * u ^ 2 - 3300 * u + 1) ^ 2 * (8664 * u ^ 3 + 13164 * u ^ 2 + 12882 * u + 1) ^ 2 := by
  rw [P_eq_printed]
  unfold Pprinted
  ring

/-! ### The CM point `u₀ = v₀ = 1/19602` -/

/- `u₀ = v₀ = 1/19602`. -/
noncomputable def u₀ : ℝ := 1 / 19602

private theorem Pu_u₀ :
    evalM (dU monos) u₀ u₀ =
      2276213437463821360197862916793720792678400000000 /
        119749754733610571806887575890296261548632641 := by
  simp only [evalM, dU, monos, flat, Prows, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

private theorem Pv_u₀ :
    evalM (dV monos) u₀ u₀ =
      (2276213437463821360197862916793720792678400000000 /
        119749754733610571806887575890296261548632641 : ℝ) := by
  simp only [evalM, dV, monos, flat, Prows, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

private theorem Puu_u₀ :
    evalM (dU (dU monos)) u₀ u₀ =
      (-21461060469654737681789685565523366917431434936320000000 /
        1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dU, monos, flat, Prows, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

private theorem Pvu_u₀ :
    evalM (dV (dU monos)) u₀ u₀ =
      (379287984747775668360393164590979054855547183431680000000 /
        1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dU, dV, monos, flat, Prows, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

private theorem Puv_u₀ :
    evalM (dU (dV monos)) u₀ u₀ =
      (379287984747775668360393164590979054855547183431680000000 /
        1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dU, dV, monos, flat, Prows, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

private theorem Pvv_u₀ :
    evalM (dV (dV monos)) u₀ u₀ =
      (-21461060469654737681789685565523366917431434936320000000 /
        1173667346144117214279305131300793659438148514441 : ℝ) := by
  simp only [evalM, dV, monos, flat, Prows, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u₀]
  norm_num

/-! ### Derivatives of any branch through `(u₀, v₀)` -/

/- Differentiating `P(u, v(u)) = 0` once, at any point. -/
private theorem deriv_relation (v : ℝ → ℝ) (x v₁ : ℝ) (hv : HasDerivAt v v₁ x)
    (hP : ∀ᶠ y in 𝓝 x, P y (v y) = 0) :
    evalM (dU monos) x (v x) + evalM (dV monos) x (v x) * v₁ = 0 :=
  (hasDerivAt_evalM monos hv).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hP.mono fun _ hy => hy))

/- `v′(u₀) = -1` for every branch differentiable at `u₀`. -/
private theorem branch_deriv (v : ℝ → ℝ) (v₁ : ℝ) (h₀ : v u₀ = u₀) (hv : HasDerivAt v v₁ u₀)
    (hP : ∀ᶠ u in 𝓝 u₀, P u (v u) = 0) : v₁ = -1 := by
  have h := deriv_relation v u₀ v₁ hv hP
  rw [h₀, Pu_u₀, Pv_u₀] at h
  linear_combination
    ((2276213437463821360197862916793720792678400000000 /
      119749754733610571806887575890296261548632641 : ℝ))⁻¹ * h

/- `v″(u₀) = 352119040/9801` for every branch twice differentiable at `u₀`. Here `w` is the
derivative of `v` near `u₀`. -/
private theorem branch_second (v w : ℝ → ℝ) (v₂ : ℝ) (h₀ : v u₀ = u₀)
    (hvw : ∀ᶠ u in 𝓝 u₀, HasDerivAt v (w u) u) (hw : HasDerivAt w v₂ u₀)
    (hP : ∀ᶠ u in 𝓝 u₀, P u (v u) = 0) : w u₀ = -1 ∧ v₂ = 352119040 / 9801 := by
  have hw₀ : w u₀ = -1 := branch_deriv v (w u₀) h₀ hvw.self_of_nhds hP
  refine ⟨hw₀, ?_⟩
  have hg : ∀ᶠ u in 𝓝 u₀,
      evalM (dU monos) u (v u) + evalM (dV monos) u (v u) * w u = 0 := by
    filter_upwards [hvw, hP.eventually_nhds] with u hu hPu
    exact deriv_relation v u (w u) hu hPu
  have hv₀ := hvw.self_of_nhds
  have hd := (hasDerivAt_evalM (dU monos) hv₀).add ((hasDerivAt_evalM (dV monos) hv₀).mul hw)
  have h := hd.unique ((hasDerivAt_const u₀ (0 : ℝ)).congr_of_eventuallyEq hg)
  rw [h₀, hw₀, Puu_u₀, Pvu_u₀, Puv_u₀, Pvv_u₀, Pv_u₀] at h
  linear_combination
    ((2276213437463821360197862916793720792678400000000 /
      119749754733610571806887575890296261548632641 : ℝ))⁻¹ * h

/-! ### Propagation through `u² = αβ`, `v² = (1-α)(1-β)` to the multiplier -/

/- `α₀ = 1/2 - 910√29/9801`. -/
noncomputable def α₀ : ℝ := 1 / 2 - 910 * √29 / 9801

/- `β₀ = 1/2 + 910√29/9801`. -/
noncomputable def β₀ : ℝ := 1 / 2 + 910 * √29 / 9801

private lemma sq29 : √29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)

private lemma sqrt29_ne : √29 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem α₀_mul_β₀ : α₀ * β₀ = u₀ ^ 2 := by
  unfold α₀ β₀ u₀; linear_combination (-(910 / 9801 : ℝ) ^ 2) * sq29

theorem one_sub_α₀ : 1 - α₀ = β₀ := by unfold α₀ β₀; ring

private lemma deriv_eq_of_eventuallyEq {F G : ℝ → ℝ} {F' G' x : ℝ} (hF : HasDerivAt F F' x)
    (hG : HasDerivAt G G' x) (h : ∀ᶠ y in 𝓝 x, F y = G y) : F' = G' :=
  hF.unique (hG.congr_of_eventuallyEq h)

private lemma eventually_deriv_eq {F G F' G' : ℝ → ℝ} {x : ℝ}
    (hF : ∀ᶠ y in 𝓝 x, HasDerivAt F (F' y) y) (hG : ∀ᶠ y in 𝓝 x, HasDerivAt G (G' y) y)
    (h : ∀ᶠ y in 𝓝 x, F y = G y) : ∀ᶠ y in 𝓝 x, F' y = G' y := by
  filter_upwards [hF, hG, h.eventually_nhds] with y h1 h2 h3
  exact deriv_eq_of_eventuallyEq h1 h2 h3

/- The data a modular (analytic) argument must supply: functions `v, α, β` near `u₀` with
first derivatives `w, a, b` near `u₀` and second derivatives `v₂, a₂, b₂` at `u₀`, satisfying
Russell's form `P(u, v) = 0`, `u² = αβ`, `v² = (1-α)(1-β)` through the CM point. -/
structure RussellJet (v w α β a b : ℝ → ℝ) (v₂ a₂ b₂ : ℝ) : Prop where
  v_u₀ : v u₀ = u₀
  hvw : ∀ᶠ u in 𝓝 u₀, HasDerivAt v (w u) u
  hw : HasDerivAt w v₂ u₀
  hP : ∀ᶠ u in 𝓝 u₀, P u (v u) = 0
  hprod : ∀ᶠ u in 𝓝 u₀, α u * β u = u ^ 2
  hcompl : ∀ᶠ u in 𝓝 u₀, (1 - α u) * (1 - β u) = v u ^ 2
  hαa : ∀ᶠ u in 𝓝 u₀, HasDerivAt α (a u) u
  hβb : ∀ᶠ u in 𝓝 u₀, HasDerivAt β (b u) u
  ha : HasDerivAt a a₂ u₀
  hb : HasDerivAt b b₂ u₀
  α_u₀ : α u₀ = α₀
  β_u₀ : β u₀ = β₀

namespace RussellJet

variable {v w α β a b : ℝ → ℝ} {v₂ a₂ b₂ : ℝ}

lemma hsum (J : RussellJet v w α β a b v₂ a₂ b₂) :
    ∀ᶠ u in 𝓝 u₀, α u + β u = 1 + u ^ 2 - v u ^ 2 := by
  filter_upwards [J.hprod, J.hcompl] with u h1 h2
  linear_combination h1 - h2

lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

/- First derivative of `u² = αβ`. -/
lemma E1 (J : RussellJet v w α β a b v₂ a₂ b₂) :
    ∀ᶠ u in 𝓝 u₀, a u * β u + α u * b u = 2 * u :=
  eventually_deriv_eq (F := fun u => α u * β u) (G := fun u => u ^ 2)
    (by filter_upwards [J.hαa, J.hβb] with u h1 h2; exact h1.mul h2)
    (Filter.Eventually.of_forall hasDerivAt_sq) J.hprod

/- First derivative of `α + β = 1 + u² - v²`. -/
lemma E2 (J : RussellJet v w α β a b v₂ a₂ b₂) :
    ∀ᶠ u in 𝓝 u₀, a u + b u = 2 * u - 2 * v u * w u := by
  refine eventually_deriv_eq (F := fun u => α u + β u) (G := fun u => 1 + u ^ 2 - v u ^ 2)
    (by filter_upwards [J.hαa, J.hβb] with u h1 h2; exact h1.add h2) ?_ J.hsum
  filter_upwards [J.hvw] with u h
  exact (((hasDerivAt_sq u).const_add 1).sub (h.pow 2)).congr_deriv (by simp)

/- `α′(u₀) = β′(u₀) = 1/9801`. -/
theorem first (J : RussellJet v w α β a b v₂ a₂ b₂) : a u₀ = 1 / 9801 ∧ b u₀ = 1 / 9801 := by
  obtain ⟨hw₀, -⟩ := branch_second v w v₂ J.v_u₀ J.hvw J.hw J.hP
  have e1 := J.E1.self_of_nhds
  have e2 := J.E2.self_of_nhds
  rw [J.α_u₀, J.β_u₀] at e1
  rw [J.v_u₀, hw₀] at e2
  unfold α₀ β₀ at e1
  have hu : u₀ = 1 / 19602 := rfl
  have key : 910 / 9801 * √29 * (a u₀ - b u₀) = 0 := by linear_combination e1 - e2 / 2
  have hab : a u₀ = b u₀ := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h (mul_ne_zero (by norm_num) sqrt29_ne)
    · linarith
  constructor <;> linarith [hu]

/- `α″(u₀)` and `β″(u₀)` as stated by Guillera. -/
theorem second (J : RussellJet v w α β a b v₂ a₂ b₂) :
    a₂ = -176059520 / 96059601 + 67432 / 94743 * √29 ∧
      b₂ = -176059520 / 96059601 - 67432 / 94743 * √29 := by
  obtain ⟨hw₀, hv₂⟩ := branch_second v w v₂ J.v_u₀ J.hvw J.hw J.hP
  obtain ⟨ha₀, hb₀⟩ := J.first
  have hα := J.hαa.self_of_nhds
  have hβ := J.hβb.self_of_nhds
  have hv := J.hvw.self_of_nhds
  -- second derivative of `u² = αβ`
  have f1 := deriv_eq_of_eventuallyEq ((J.ha.mul hβ).add (hα.mul J.hb))
    ((hasDerivAt_id u₀).const_mul 2) J.E1
  -- second derivative of `α + β = 1 + u² - v²`
  have f2 := deriv_eq_of_eventuallyEq (J.ha.add J.hb)
    (((hasDerivAt_id u₀).const_mul 2).sub ((hv.const_mul 2).mul J.hw)) J.E2
  rw [J.α_u₀, J.β_u₀, ha₀, hb₀] at f1
  rw [J.v_u₀, hw₀, hv₂] at f2
  unfold α₀ β₀ at f1
  unfold u₀ at f2
  have key : 910 / 9801 * √29 * (a₂ - b₂) = 122726240 / 32019867 := by
    linear_combination f1 - f2 / 2
  have hdiff : a₂ - b₂ = 134864 / 94743 * √29 := by
    linear_combination (9801 / (910 * 29) : ℝ) * √29 * key - ((a₂ - b₂) / 29) * sq29
  constructor
  · linear_combination f2 / 2 + hdiff / 2
  · linear_combination f2 / 2 - hdiff / 2

end RussellJet

end Guillera1103.Russell29

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
