# Langmuir–Hinshelwood Rate Maximum versus Eley–Rideal Monotonicity

The Langmuir–Hinshelwood rate for co-adsorbed reactants has a unique maximum in one reactant's pressure, at $K_Ap_A=1+K_Bp_B$, and then decays like $1/p_A$ (self-poisoning), whereas the Eley–Rideal rate increases strictly and saturates, so a rate maximum discriminates the mechanisms.

Let $k,K_A,K_B>0$ and fix $p_B>0$. For $p_A>0$ define the Langmuir–Hinshelwood rate (competitive Langmuir adsorption of A and B, reaction between adsorbed A and adsorbed B) and the Eley–Rideal rate (adsorbed A reacting with gas-phase B)

$$
r_{LH}(p_A)=\frac{kK_AK_Bp_Ap_B}{(1+K_Ap_A+K_Bp_B)^2},\qquad r_{ER}(p_A)=\frac{kK_Ap_Ap_B}{1+K_Ap_A}.
$$

**(i)** $r_{LH}$ is strictly increasing on $(0,p_A^*]$ and strictly decreasing on $[p_A^*,\infty)$, where $K_Ap_A^*=1+K_Bp_B$, with maximum value

$$
r_{LH}(p_A^*)=\frac{kK_Bp_B}{4(1+K_Bp_B)},
$$

and $p_A\,r_{LH}(p_A)\to kK_Bp_B/K_A$ as $p_A\to\infty$.

**(ii)** $r_{ER}$ is strictly increasing on $(0,\infty)$ and $r_{ER}(p_A)\to kp_B$ as $p_A\to\infty$.

**(iii)** Consequently, if a measured rate law $r(p_A)$ at fixed $p_B$ has an interior strict local maximum, it is not of Eley–Rideal form for any positive $k,K_A$.

## Context

Bimolecular surface reactions are classified by whether both reactants must be adsorbed. The characteristic rate maximum and inhibition at high pressure of one reactant, as in CO oxidation on platinum, is the classic kinetic signature of the Langmuir–Hinshelwood mechanism.

## Depends on

None.

## Proof depends on

None.

## Expansion

Put $x=K_Ap_A$ and $\beta=1+K_Bp_B$; then $r_{LH}$ is a positive multiple of $g(x)=x/(\beta+x)^2$, and $g'(x)=(\beta-x)/(\beta+x)^3$, which is positive for $x<\beta$ and negative for $x>\beta$. Evaluating at $x=\beta$ gives the maximum, and $xg(x)\to1$ gives the asymptotics. For Eley–Rideal, $x/(1+x)$ has derivative $(1+x)^{-2}>0$ and limit $1$. Part (iii) follows because a strictly increasing function has no interior strict local maximum. The prerequisites are the Langmuir competitive-adsorption coverages $\theta_A=K_Ap_A/(1+K_Ap_A+K_Bp_B)$, $\theta_B=K_Bp_B/(1+K_Ap_A+K_Bp_B)$, $r_{LH}=k\theta_A\theta_B$, $r_{ER}=k\theta_Ap_B$ for noncompetitive B, and one-variable calculus.

## Sources

- [I. Langmuir, Part II.—"Heterogeneous reactions". Chemical reactions on surfaces, Trans. Faraday Soc. 17 (1922) 607–620](https://doi.org/10.1039/TF9221700607)
