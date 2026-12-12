# Fano Asymmetric Lineshape Theorem

When one discrete state interacts with one continuum, exact diagonalization makes every transition probability into the mixed continuum equal the unperturbed one times the Fano profile $(q+\epsilon)^2/(1+\epsilon^2)$, which vanishes at $\epsilon=-q$.

Let $\phi$ be a normalized discrete state and $\{\psi_{E'}\}_{E'\in I}$ a continuum on an open interval $I\subset\mathbb{R}$, orthogonal to $\phi$ and normalized by $\langle\psi_{E'},\psi_{E''}\rangle=\delta(E'-E'')$, and let $H$ act on their span by

$$
\langle\phi,H\phi\rangle=E_\phi, \qquad \langle\psi_{E''},H\psi_{E'}\rangle=E'\delta(E'-E''), \qquad \langle\psi_{E'},H\phi\rangle=V_{E'} .
$$

Assume all of $V_{E'}$, $\langle\phi,Tg\rangle$ and $\langle\psi_{E'},Tg\rangle$ are real (a real basis), where $g$ is an initial state and $T$ a transition operator; assume $E'\mapsto V_{E'}$ is Hoelder continuous and square integrable on $I$, and fix $E\in I$ with $V_E\neq0$ and $\langle\psi_E,Tg\rangle\neq0$. Define

$$
F(E)=\mathrm{P.V.}\int_I\frac{V_{E'}^2}{E-E'}\,dE', \qquad \Gamma=2\pi V_E^2, \qquad \epsilon=\frac{E-E_\phi-F(E)}{\Gamma/2},
$$

the modified discrete state $\Phi=\phi+\mathrm{P.V.}\int_I\frac{V_{E'}}{E-E'}\psi_{E'}\,dE'$, and the shape index

$$
q=\frac{\langle\Phi,Tg\rangle}{\pi V_E\,\langle\psi_E,Tg\rangle} .
$$

Then $H$ has, at energy $E$, a unique (up to phase) generalized eigenvector $\Psi_E$ in the span of $\phi$ and the continuum normalized by $\langle\Psi_E,\Psi_{E''}\rangle=\delta(E-E'')$, and

$$
\frac{|\langle\Psi_E,Tg\rangle|^2}{|\langle\psi_E,Tg\rangle|^2}=\frac{(q+\epsilon)^2}{1+\epsilon^2} .
$$

In particular the ratio vanishes at $\epsilon=-q$, attains its maximum $1+q^2$ at $\epsilon=1/q$ when $q\neq0$, and tends to $1$ as $|\epsilon|\to\infty$. The coefficient of $\phi$ in $\Psi_E$ has squared modulus $V_E^2/((E-E_\phi-F(E))^2+\pi^2V_E^4)$.

## Context

Fano profiles describe asymmetric lines in autoionization, predissociation, photoionization near Rydberg series and many nanophotonic systems; the $q$ parameter measures the relative strength of the discrete and direct continuum paths.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $\Psi_E=a\phi+\int b_{E'}\psi_{E'}\,dE'$ and solve the eigenvalue equations; the continuum equation gives $b_{E'}=\left(\mathrm{P.V.}\frac{1}{E-E'}+z(E)\delta(E-E')\right)V_{E'}a$, and the discrete equation fixes $z(E)=(E-E_\phi-F(E))/V_E^2$. Delta normalization, computed with the Poincare-Bethe identity for products of principal values, gives $|a|^2=V_E^2/((E-E_\phi-F)^2+\pi^2V_E^4)$, equivalently $a=\sin\Delta/(\pi V_E)$ with $\tan\Delta=-\pi V_E^2/(E-E_\phi-F)$. Then $\langle\Psi_E,Tg\rangle=a\langle\Phi,Tg\rangle-\cos\Delta\langle\psi_E,Tg\rangle$ up to sign, and eliminating $\Delta$ with $\epsilon=-\cot\Delta$ gives the profile. Prerequisites are rigorous handling of delta-normalized generalized eigenvectors (Friedrichs model), the Poincare-Bethe principal-value product formula, and Hoelder regularity for principal values.

## Sources

- U. Fano, Effects of Configuration Interaction on Intensities and Phase Shifts, Phys. Rev. 124, 1866-1878 (1961): [doi:10.1103/PhysRev.124.1866](https://doi.org/10.1103/PhysRev.124.1866)
