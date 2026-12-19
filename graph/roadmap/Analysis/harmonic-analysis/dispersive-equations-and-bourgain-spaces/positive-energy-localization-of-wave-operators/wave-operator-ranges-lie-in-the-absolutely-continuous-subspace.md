# Wave-operator ranges lie in the absolutely continuous subspace

**Lemma (Teschl, §12.3, (12.33) and the argument before Theorem 12.11, pp. 290–291).** Let $H_0=-\Delta$ and $H=H_0+V$ act in the complex Hilbert space $L^2(\mathbb R^n)$ with common domain $H^2(\mathbb R^n)$. Assume $V$ is a real multiplication operator defined on this domain and satisfies $\|Vu\|_2\le a\|H_0u\|_2+b\|u\|_2$ for all $u$ in the domain, with $0\le a<1$ and $b\ge0$. Assume also that $r\mapsto\|\mathbf 1_{\{|x|\ge r\}}V(H_0+iI)^{-1}\|$ is integrable on $[0,\infty)$, where $I$ is the identity and the outer norm is the operator norm.

Let $\Omega_\pm$ be the wave operators, the strong limits of $e^{itH}e^{-itH_0}$ as $t\to\pm\infty$. Each range reduces $H$, and the restriction of $H$ to that range is unitarily equivalent to $H_0$. Since the scalar spectral measures of $H_0$ are absolutely continuous with respect to Lebesgue measure, each range lies in the absolutely continuous spectral subspace of $H$. In particular, $P^{\mathrm{sc}}\Omega_\pm=P^{\mathrm{pp}}\Omega_\pm=0$, where $P^{\mathrm{sc}}$ and $P^{\mathrm{pp}}$ are the singular continuous and pure point spectral projections of $H$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=303), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, (12.29)–(12.30) and Lemma 12.7, p. 289; (12.33), p. 290; argument immediately before Theorem 12.11, p. 291; reducing-range argument following (12.41), p. 292; §3.3, (3.86)–(3.87) and Lemma 3.18, pp. 118–119.
