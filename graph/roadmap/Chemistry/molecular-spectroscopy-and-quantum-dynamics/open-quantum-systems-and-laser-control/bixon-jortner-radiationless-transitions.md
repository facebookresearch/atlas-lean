# Bixon-Jortner Radiationless Transition Theorem

A discrete state coupled uniformly to an infinite equally spaced ladder has exactly solvable eigenstates with Lorentzian weights, and its survival probability is exactly $e^{-\Gamma t/\hbar}$ with $\Gamma=2\pi v^2\rho$ up to the recurrence time $2\pi\hbar\rho$.

Let $E_s\in\mathbb R$, $E_0\in\mathbb R$, $\rho>0$ and $v>0$. The model has a zero-order state $|s\rangle$ of energy $E_s$ and background states $|l\rangle$, $l\in\mathbb Z$, of energies $E_l=E_0+l/\rho$, with $\langle l|H|s\rangle=v$ for all $l$ and no coupling among the $|l\rangle$. Since $\sum_lv^2=\infty$, the Hamiltonian is defined through its resolvent: for $\operatorname{Im}z>0$ let $\Sigma(z)=\lim_{M\to\infty}\sum_{|l|\le M}\frac{v^2}{z-E_l}=\pi v^2\rho\cot\big(\pi\rho(z-E_0)\big)$ and $G(z)=(z-E_s-\Sigma(z))^{-1}$, the Stieltjes transform of the spectral measure $\mu_s$ of $|s\rangle$; the survival amplitude is $A(t)=\int e^{-iEt/\hbar}\,d\mu_s(E)$. Put $\Gamma=2\pi v^2\rho$.

**Theorem.** (i) The eigenvalues are the real solutions $E_n$ of

$$
E-E_s=\pi v^2\rho\cot\big(\pi\rho(E-E_0)\big),
$$

exactly one in each interval $(E_l,E_{l+1})$, and $\mu_s=\sum_na_n^2\delta_{E_n}$ with $\sum_na_n^2=1$ and

$$
a_n^2=\frac{v^2}{(E_n-E_s)^2+v^2+\Gamma^2/4}.
$$

(ii) For $0\le t<2\pi\hbar\rho$,

$$
A(t)=\exp\Big(-\frac{iE_st}{\hbar}-\frac{\Gamma t}{2\hbar}\Big),\qquad |A(t)|^2=e^{-\Gamma t/\hbar}.
$$

(iii) Consequently the population remaining at the recurrence time is $e^{-2\pi\Gamma\rho}$, which is negligible exactly in the statistical limit $\Gamma\rho\gg 1$, equivalently $v\rho\gg 1$, where the decay is effectively irreversible.

## Context

The Bixon-Jortner model explains why internal conversion and intersystem crossing in isolated large molecules are irreversible exponential decays although the molecule is a closed system with a discrete spectrum: a dense vibronic quasicontinuum acts as a reservoir until the recurrence time.

## Depends on

None.

## Proof depends on

None.

## Expansion

The cotangent form of $\Sigma$ is the partial-fraction expansion $\pi\cot(\pi x)=\lim_M\sum_{|l|\le M}(x-l)^{-1}$; poles of $G$ are the $E_n$ with residues $(1-\Sigma'(E_n))^{-1}$, and $\sum_l(x-l)^{-2}=\pi^2/\sin^2(\pi x)$ together with the eigenvalue equation gives $a_n^2$, while $-iyG(iy)\to 1$ as $y\to\infty$ gives total mass $1$. For (ii), on the line $\operatorname{Im}z=\eta$ the expansion $\cot w=-i(1+2\sum_{m\ge1}e^{2imw})$ gives $G(z)^{-1}=z-E_s+\frac{i\Gamma}{2}+i\Gamma\sum_{m\ge1}e^{2\pi im\rho(z-E_0)}$, and for large $\eta$ the geometric series in the last term converges uniformly. In the inverse transform $A(t)=\frac{i}{2\pi}\int_{\operatorname{Im}z=\eta}e^{-izt/\hbar}G(z)\,dz$, every term carrying $e^{2\pi iM\rho z}$ with $M\ge1$ vanishes for $t<2\pi\hbar M\rho$ by closing the contour in the upper half-plane, leaving only the pole at $E_s-i\Gamma/2$. Prerequisites are spectral measures and Stieltjes inversion for Herglotz functions, the definition of the singular rank-one-type Hamiltonian through its resolvent, the cotangent partial-fraction expansions, and Jordan-lemma contour estimates.

## Sources

- [M. Bixon, J. Jortner, Intramolecular Radiationless Transitions, J. Chem. Phys. 48, 715-726 (1968)](https://doi.org/10.1063/1.1668703)
