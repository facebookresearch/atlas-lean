# Basic TMDD model and its conservation laws

**Model.** Let $L(t)$, $R(t)$ and $RL(t)$ be the concentrations of free ligand (drug), free target (receptor) and ligand–target complex in the central compartment. The basic target-mediated drug disposition model is

$$
\begin{aligned}
\frac{dL}{dt} &= k_f - k_{on} L R + k_{off} RL - k_{e(L)} L,\\
\frac{dR}{dt} &= k_{in} - k_{out} R - k_{on} L R + k_{off} RL,\\
\frac{dRL}{dt} &= k_{on} L R - k_{off} RL - k_{e(RL)} RL,
\end{aligned}
$$

with all rate constants positive except the infusion rate $k_f \ge 0$. Target is synthesized at zero-order rate $k_{in}$ and degraded at rate $k_{out}$; free ligand is eliminated at rate $k_{e(L)}$ and the complex is internalized at rate $k_{e(RL)}$. Before dosing the system is at baseline $L = RL = 0$, $R = R_0 := k_{in}/k_{out}$. A bolus dose gives $k_f = 0$, $L(0) = L_0 = D/V_c$; a constant-rate infusion gives $k_f = \mathrm{In}_L/V_c > 0$, $L(0) = 0$.

## Remarks

The source's claims beyond the statement above. Peletier and Gabrielsson put $L_{tot} = L + RL$ and $R_{tot} = R + RL$ (Introduction, (3)) and deduce from the system the conservation laws (Introduction, (4))

$$\frac{dL_{tot}}{dt} = k_f - k_{e(L)} L - k_{e(RL)} RL, \qquad \frac{dR_{tot}}{dt} = k_{in} - k_{out} R - k_{e(RL)} RL,$$

in which $k_{on}$ and $k_{off}$ do not appear. In the proof of their Lemma 2 (Appendix 3), for a bolus dose ($k_f = 0$) with $L(0) = L_0$, $R(0) = R_0$ and $RL(0) = 0$, they conclude from (4) that $L_{tot}(t)$ does not increase with $t$. `Domains.Biology.Biophysics.TargetMediatedDrugDisposition.hasDerivAt_totalLigand_totalTarget` states the conservation laws for any real constants, at any time where the trajectory has the vector field of the model as its derivative. `Domains.Biology.Biophysics.TargetMediatedDrugDisposition.antitoneOn_totalLigand_of_bolus` proves that $L+RL$ is non-increasing on the part of a convex time set $I$ at or after $t_0\in I$, for a solution on $I$ with $k_f=0$, all other rates nonnegative, and $(L(t_0),R(t_0),RL(t_0))=(L_0,k_{in}/k_{out},0)$ for $L_0\ge0$. In this Lean result, a quotient with denominator zero is read as zero.

## Expansion

Summing the ligand and complex equations cancels the binding and unbinding terms, and likewise for target and complex. With high affinity ($k_{off}/k_{on}$ small relative to $R_0$ and $L_0$) a bolus profile shows distinct phases: fast binding, linear elimination of excess ligand, a target-mediated phase, and a terminal phase; the conservation laws and the target bounds organize their analysis, and in suitable regimes a Michaelis–Menten elimination model approximates the full system.

## Sources

- L. A. Peletier and J. Gabrielsson, "Dynamics of target-mediated drug disposition: characteristic profiles and parameter identification", *Journal of Pharmacokinetics and Pharmacodynamics* (2012), system (1), baseline steady state (2), totals (3) and conservation laws (4); Appendix 3, proof of Lemma 2. <https://doi.org/10.1007/s10928-012-9260-6> (PMC3446204)
