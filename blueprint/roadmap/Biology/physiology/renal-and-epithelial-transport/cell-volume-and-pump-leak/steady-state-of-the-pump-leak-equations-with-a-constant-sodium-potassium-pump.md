# Steady state of the pump–leak equations with a constant sodium–potassium pump

Consider a single spatially uniform cell of volume $w$ with a pliant membrane, permeable to water, $\mathrm{Na}^+$, $\mathrm{K}^+$
and $\mathrm{Cl}^-$, in an infinite bath of fixed composition. The cell contains a fixed amount $X_i > 0$ of impermeant solute
of valence $z_X$, with $[X]_i = X_i/w$. The bath contains impermeant solute at concentration $[Y]_e$ and has osmolarity
$O_e = [\mathrm{Na}^+]_e + [\mathrm{K}^+]_e + [\mathrm{Cl}^-]_e + [Y]_e$. The pump–leak equations are

$$F\, \frac{d(w[\mathrm{Na}^+]_i)}{dt} = -g_{\mathrm{Na}}(V - E_{\mathrm{Na}}) - \nu p, \qquad
F\, \frac{d(w[\mathrm{K}^+]_i)}{dt} = -g_{\mathrm{K}}(V - E_{\mathrm{K}}) + \kappa p,$$

$$F\, \frac{d(w[\mathrm{Cl}^-]_i)}{dt} = g_{\mathrm{Cl}}(V - E_{\mathrm{Cl}}), \qquad \frac{dw}{dt} = P_f \nu_w\,(O_i - O_e).$$

**Notation.**
- The intracellular osmolarity is $O_i = [\mathrm{Na}^+]_i + [\mathrm{K}^+]_i + [\mathrm{Cl}^-]_i + [X]_i$.
- The Nernst potentials are $E_{\mathrm{ion}} = \frac{RT}{F z_{\mathrm{ion}}}\ln([\mathrm{ion}]_e/[\mathrm{ion}]_i)$, and the
  conductances are Ohmic, $g_{\mathrm{Na}}, g_{\mathrm{K}}, g_{\mathrm{Cl}} > 0$.
- A constant pump rate $p \ge 0$ moves $\nu$ sodium ions out and $\kappa$ potassium ions in per cycle.
- The bath concentrations satisfy $[\mathrm{Cl}^-]_e, [\mathrm{Na}^+]_e, [\mathrm{K}^+]_e > 0$ and $[Y]_e\ge0$, so
  $O_e > 0$. Strict positivity of all three permeant-ion concentrations is a page restriction needed for the Nernst potentials.
- This page takes $F,R,T,P_f,\nu_w>0$; these conditions make the Nernst expressions defined and let a stationary volume imply $O_i=O_e$.

**Electroneutrality.** The source's Eq. (5) states it as an approximation, $Q_i \sim 0$. The source justifies it by the
smallness of $\epsilon = CRT/(F^2 X_i) \approx 3 \times 10^{-12}$ in the nondimensionalized Eq. (4). This page takes it as a
hypothesis:

$$[\mathrm{Na}^+]_i + [\mathrm{K}^+]_i - [\mathrm{Cl}^-]_i + z_X [X]_i = 0 .$$

Write

$$B_p = [\mathrm{Cl}^-]_e\left([\mathrm{Na}^+]_e\, e^{-F\nu p/(RT g_{\mathrm{Na}})} + [\mathrm{K}^+]_e\, e^{F\kappa p/(RT g_{\mathrm{K}})}\right) > 0 .$$

**Claim (derived on this page).** Consider a steady state of these equations, together with the electroneutrality
hypothesis, at which the cell has finite volume $w > 0$ and every intracellular concentration is positive. Then
$B_p < O_e^2/4$, and

$$[X]_i^{ss} = \begin{cases}
\dfrac{O_e - \sqrt{4(1 - z_X^2) B_p + z_X^2 O_e^2}}{1 - z_X^2}, & z_X^2 \ne 1, \\[2ex]
\dfrac{O_e^2 - 4B_p}{2 O_e}, & z_X^2 = 1,
\end{cases}$$

$$[\mathrm{Cl}^-]_i^{ss} = \tfrac12\bigl(O_e + (z_X - 1)[X]_i^{ss}\bigr), \qquad
[\mathrm{Na}^+]_i^{ss} = \frac{2[\mathrm{Cl}^-]_e [\mathrm{Na}^+]_e\, e^{-F\nu p/(RT g_{\mathrm{Na}})}}{O_e + (z_X - 1)[X]_i^{ss}}, \qquad
[\mathrm{K}^+]_i^{ss} = \frac{2[\mathrm{Cl}^-]_e [\mathrm{K}^+]_e\, e^{F\kappa p/(RT g_{\mathrm{K}})}}{O_e + (z_X - 1)[X]_i^{ss}},$$

$$w^{ss} = \frac{X_i}{[X]_i^{ss}}, \qquad V^{ss} = \frac{RT}{F}\ln\frac{O_e + (z_X - 1)[X]_i^{ss}}{2[\mathrm{Cl}^-]_e} .$$

Conversely, if $B_p < O_e^2/4$, these values are a steady state with positive concentrations and finite positive volume.

**Proof.**
1. At a steady state with $w > 0$, all four time derivatives vanish.
   - The chloride equation gives $V = E_{\mathrm{Cl}}$, so $[\mathrm{Cl}^-]_i = [\mathrm{Cl}^-]_e\,u^{-1}$ with $u = e^{-FV/(RT)}$.
   - The sodium equation gives $[\mathrm{Na}^+]_i = [\mathrm{Na}^+]_e\, u\, e^{-F\nu p/(RT g_{\mathrm{Na}})}$.
   - The potassium equation gives $[\mathrm{K}^+]_i = [\mathrm{K}^+]_e\, u\, e^{F\kappa p/(RT g_{\mathrm{K}})}$.
   - Hence $S c = B_p$, with $S = [\mathrm{Na}^+]_i + [\mathrm{K}^+]_i$ and $c = [\mathrm{Cl}^-]_i$.
2. The volume equation gives $O_i = O_e$, that is, $S + c + X = O_e$ with $X = [X]_i$. Electroneutrality gives
   $S - c = -z_X X$. So $S = \tfrac12(O_e - (1 + z_X)X)$ and $c = \tfrac12(O_e + (z_X - 1)X)$.
3. Substituting into $S c = B_p$ gives $q(X) = 0$, where $q(X) := (1 - z_X^2)X^2 - 2O_e X + O_e^2 - 4B_p$.
4. Positive $S$ and $c$ require $S + c = O_e - X > 0$, so $X \in (0, O_e)$. Now $q(O_e) = -z_X^2 O_e^2 - 4B_p < 0$, while
   $q(0) = O_e^2 - 4B_p$. On $[0, O_e]$, $q$ is convex if $z_X^2 < 1$. If $z_X^2 \ge 1$ it is strictly decreasing there,
   since $q'(X) = 2(1 - z_X^2)X - 2O_e < 0$.
   - If $B_p \ge O_e^2/4$, then $q(0) \le 0$, and in both cases $q < 0$ on $(0, O_e]$. There is no admissible root.
   - If $B_p < O_e^2/4$, then $q(0) > 0 > q(O_e)$, and in both cases $q$ has exactly one zero in $(0, O_e)$. By the
     quadratic formula, the roots are $\bigl(O_e \pm \sqrt{z_X^2 O_e^2 + 4(1 - z_X^2)B_p}\bigr)/(1 - z_X^2)$ when
     $z_X^2 \ne 1$, and the root is $(O_e^2 - 4B_p)/(2O_e)$ when $z_X^2 = 1$.
     - For $z_X^2 < 1$, the plus root is at least $O_e/(1 - z_X^2) \ge O_e$.
     - For $z_X^2 > 1$, the plus root is negative.

     So the admissible root is the one displayed.
5. That root gives $S, c > 0$, and so positive $[\mathrm{Na}^+]_i$ and $[\mathrm{K}^+]_i$. Then $u = [\mathrm{Cl}^-]_e/c$ gives the
   sodium, potassium and potential formulas, and $w = X_i/X$ follows. The converse follows by reversing these steps.

With $p = 0$ these are the passive Donnan equilibrium of a cell in the bath. That is the single-cell case of the
[passive Donnan equilibrium of the two-compartment pump–leak model](../../../systems-biology/two-compartment-pump-leak-model/passive-donnan-equilibrium-of-the-two-compartment-pump-leak-model.md).

## Depends on

None.

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the article's original JATS. It uses display equations
(1), (2), (5), (6), the pump terms $p_{\mathrm{Na}} = -\nu p_{NKA}$ and $p_{\mathrm{K}} = \kappa p_{NKA}$, and Eqs. (16)–(19), all
read as MathML trees. It also uses the assumptions list and the statement that the membrane is pliant with no
transmembrane pressure, so the pressure term of Eq. (2) is zero.

**Discrepancy with the printed formula.** The claim and its proof are derived on this page from the steady-state forms of
the named source equations: (2) with no transmembrane pressure, (5), (6a)–(6c), the Nernst potentials and the pump
terms. They are not a transcription of the source's Eq. (16). The original MathML of Eq. (16) prints
$[X]_i^{ss} = \bigl(O_e - \sqrt{4(1 - z_X^2)B_p + O_e^2}\; z_X^2\bigr)/(1 - z_X^2)$ for $z_X^2 \ne 1$, with the factor $z_X^2$
outside the square root. Its passive case, Eq. (11), has the same form, with $C_0$ in place of $B_p$. The steady-state
equations instead give $z_X^2 O_e^2$ inside the root, as stated above. The source's Eqs. (18a)–(18e) for the other
quantities agree with the claim.

In Eqs. (18b)–(18c) the markup shows the exponents with a Latin "v" and "k", and Eq. (18e) shows "In" for ln. Eq. (17)
and the pump terms settle these as $\nu$, $\kappa$ and the natural logarithm.

The source also states that the steady state is unique and globally asymptotically stable for $B_p < O_e^2/4$, by
appeal to an earlier general stability theorem for pump–leak models whose condition it says is equivalent to this one;
that equivalence and the stability claim are not part of this page. The source's detailed derivation is in its
Appendix 3, which was not read.

## Sources

- Z. Aminzare and A. R. Kay, "Mathematical modeling of intracellular osmolarity and cell volume stabilization: The Donnan
  effect and ion transport", *Journal of General Physiology* 156(8), e202413554 (2024),
  <https://doi.org/10.1085/jgp.202413554>. The page uses the PubMed Central version PMC11247275: original JATS XML
  retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (431,872 bytes, sha256
  1ae7afe48d801711aba8cc267048e831b0ed69cb297d3264c67194ed14888a97). It reads the Results: the pump–leak equations
  (1)–(6), the assumptions list, and Eqs. (16)–(19) on steady states of the NKA–pump–leak model.
