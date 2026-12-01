# Oscillation probability in a symmetric two-state decay model

In a two-state model with equal diagonal and equal off-diagonal entries of a non-Hermitian effective Hamiltonian, a system prepared in one base state is found in the other with a probability made of two decaying exponentials and an interference term oscillating at the energy difference of the eigenstates.

**Theorem.** Let $\hbar>0$, $M,\Delta\in\mathbb C$ and

$$
H=\begin{pmatrix}M&\Delta\\ \Delta&M\end{pmatrix},
$$

with eigenvalues $\lambda_\pm=M\pm\Delta$, written $\lambda_\pm=E_\pm-\tfrac i2\hbar\Gamma_\pm$ with $E_\pm,\Gamma_\pm\in\mathbb R$. Let $c(t)=e^{-iHt/\hbar}e_1$, the solution of $i\hbar\dot c=Hc$ with $c(0)=e_1$. Then for every $t\in\mathbb R$

$$
|c_1(t)|^2=\tfrac14\Big(e^{-\Gamma_+t}+e^{-\Gamma_-t}+2e^{-(\Gamma_++\Gamma_-)t/2}\cos\frac{(E_+-E_-)t}{\hbar}\Big),
$$

$$
|c_2(t)|^2=\tfrac14\Big(e^{-\Gamma_+t}+e^{-\Gamma_-t}-2e^{-(\Gamma_++\Gamma_-)t/2}\cos\frac{(E_+-E_-)t}{\hbar}\Big).
$$

In Feynman's account of the neutral K-meson, following Gell-Mann and Pais, the base states are $K^0$ and $\overline{K}{}^0$, which carry opposite strangeness, the eigenvectors $(e_1\pm e_2)/\sqrt2$ are the two particles of definite lifetime, and $\Gamma_\pm\ge0$ are their decay rates; the theorem needs no sign condition. The equal diagonal entries and the symmetric off-diagonal entries are assumptions of this model, which ignores the small violation of the combined charge-conjugation and parity symmetry found experimentally after the model was proposed.

## Depends on

None.

## Proof depends on

None.

## Expansion

The vectors $v_\pm=(e_1\pm e_2)/\sqrt2$ are eigenvectors of $H$ for $\lambda_\pm$, whatever $M$ and $\Delta$, so $e_1=(v_++v_-)/\sqrt2$ and

$$
c(t)=\tfrac12\big(e^{-i\lambda_+t/\hbar}(e_1+e_2)+e^{-i\lambda_-t/\hbar}(e_1-e_2)\big).
$$

With $e^{-i\lambda_\pm t/\hbar}=e^{-iE_\pm t/\hbar}e^{-\Gamma_\pm t/2}$, expand $|z_+\pm z_-|^2=|z_+|^2+|z_-|^2\pm2\operatorname{Re}(z_+\overline{z_-})$. When $\Delta=0$ both formulas reduce to $|c_1|^2=e^{-\Gamma t}$ and $c_2=0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 11-5 ([official online edition](https://www.feynmanlectures.caltech.edu/III_11.html#Ch11-S5)); the source treats the neutral K-meson as a two-state system with decaying eigenstates and derives the probability of finding the opposite strangeness.
