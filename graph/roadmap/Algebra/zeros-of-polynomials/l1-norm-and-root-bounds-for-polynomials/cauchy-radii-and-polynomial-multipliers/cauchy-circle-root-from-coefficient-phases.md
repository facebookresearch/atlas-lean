# A root on the Cauchy circle from coefficient phases

**Lemma (Melman, proof of Theorem 3.1(2), p. 11, equation (19) and the calculation following it).** Let $p(z)=\sum_{j=0}^{n}a_jz^j$ be a complex polynomial of degree $n\ge 2$ with all coefficients nonzero, and let $\rho(p)$ be its Cauchy radius. For each $0\le j\le n$, write $a_j=|a_j|e^{i\phi_j}$ with $\phi_j\in\mathbb R$. Set $\Delta=\phi_{n-1}-\phi_n+\pi$. Suppose that

$$ \phi_j\equiv\phi_n+(n-j)\Delta-\pi\pmod{2\pi}\qquad (0\le j<n). $$

Then $\rho(p)e^{i\Delta}$ is a zero of $p$ of modulus $\rho(p)$.

## Proof

Put $r=\rho(p)$. At $z=re^{i\Delta}$ the phase congruence puts each lower-degree term opposite the leading term. Factoring out the leading term's phase gives

$$ p(re^{i\Delta})=e^{i(\phi_n+n\Delta)}\left(|a_n|r^n-\sum_{j=0}^{n-1}|a_j|r^j\right)=0, $$

where the last equality is the defining equation for $r$.

## Depends on

- [Cauchy radius of a scalar polynomial](scalar-cauchy-radius.md)

## Related results

- [Roots lie within the Cauchy radius](roots-within-cauchy-radius.md)

## Sources

- A. Melman, [*Improved Cauchy radius for scalar and matrix polynomials*](https://doi.org/10.1090/proc/13826), *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 613–624. [arXiv:1709.03040v1](https://arxiv.org/pdf/1709.03040v1), §3, p. 11, proof of Theorem 3.1(2), equation (19) and the calculation immediately following it.
