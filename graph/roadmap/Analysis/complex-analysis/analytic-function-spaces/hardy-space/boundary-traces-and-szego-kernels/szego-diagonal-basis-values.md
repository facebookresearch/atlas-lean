# The Szegő diagonal is the sum of squared moduli of interior basis values

**Lemma (diagonal specialization of Lebl, §5.3, equation (5.2), p. 166).** Let $n\ge 1$ be an integer and let $U$ be a bounded domain in $\mathbb C^n$ with smooth boundary. Let $H=H^2(\partial U)$ be its boundary Hardy space with the surface-measure inner product, linear in the first variable. Write $P$ for Poisson extension and let $I$ be an index set. Let $(\varphi_j)_{j\in I}$ be an orthonormal family with dense linear span in $H$, and put $\Phi_j=P\varphi_j$ for each $j\in I$. For each $z\in U$, let $s_z\in H$ be the evaluation vector characterized by $(Pf)(z)=\langle f,s_z\rangle_H$ for all $f\in H$. Define the interior Szegő kernel by $S_U(z,\bar w)=\overline{(Ps_z)(w)}$ for $z,w\in U$. Then for every $z\in U$,

$$S_U(z,\bar z)=\|s_z\|_H^2=\sum_{j\in I}|\Phi_j(z)|^2,$$

where the sum is the supremum of the finite subsums.

## Depends on

- [The boundary Hardy space as a closure of holomorphic traces](boundary-trace-closure.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Interior Poisson evaluation is a bounded functional on the boundary Hardy space](interior-evaluation-of-boundary-data.md)
- [The boundary Szegő kernel represents the Poisson evaluation functional](szego-boundary-kernel.md)

## Proof depends on

- [Series formula for a diagonal operator](../../../../operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator-eq-tsum.md)

## Proof

Fix $z\in U$. Evaluating with $f=s_z$ gives

$$S_U(z,\bar z)=\overline{(Ps_z)(z)}=\overline{\langle s_z,s_z\rangle_H}=\|s_z\|_H^2.$$

For each $j\in I$, conjugate symmetry and the evaluation identity with $f=\varphi_j$ give

$$\langle s_z,\varphi_j\rangle_H=\overline{\langle\varphi_j,s_z\rangle_H}=\overline{\Phi_j(z)}.$$

Apply Parseval's identity for the orthonormal family with dense linear span. In this case the identity follows by taking the inner product of the norm-convergent basis expansion of $s_z$ against $s_z$; the expansion is the diagonal-operator series formula with every weight equal to one. Thus

$$\|s_z\|_H^2=\sum_{j\in I}|\langle s_z,\varphi_j\rangle_H|^2=\sum_{j\in I}|\Phi_j(z)|^2.$$

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.3, Poisson evaluation and its representing vector on p. 165; interior interpretation and diagonal specialization of equation (5.2) on p. 166.
