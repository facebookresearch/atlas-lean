# Global Tate zeta integral and Euler product factorization

For a number field $K$, a continuous idele class quasicharacter $\chi$ of $K^\times \backslash \mathbb{A}_K^\times$, and a factorizable adelic Schwartz–Bruhat function $f = \prod_v f_v$, the global Tate zeta integral converges absolutely for $\mathrm{Re}(s) > 1 - \sigma(\chi)$ and factors as $\prod_v Z_v(f_v, \chi_v, s)$.

Let $K$ be a number field with adele ring $\mathbb{A}_K$, idele group $\mathbb{A}_K^\times$, and adelic norm $\lvert x \rvert_{\mathbb{A}} = \prod_v \lvert x_v \rvert_v$. Let $\chi \colon \mathbb{A}_K^\times / K^\times \to \mathbb{C}^\times$ be a continuous idele class quasicharacter (Hecke character), decomposed uniquely as $\chi = \chi_0 \cdot \lvert \cdot \rvert_{\mathbb{A}}^{\sigma(\chi)}$ with $\chi_0$ unitary and $\sigma(\chi) \in \mathbb{R}$. Equip $\mathbb{A}_K^\times$ with the Tamagawa-type product measure $d^\times x = \prod_v d^\times x_v$ where $\mathrm{vol}(\mathcal{O}_v^\times) = 1$ for almost all finite places $v$.

Let $f = \prod_v f_v \in \mathcal{S}(\mathbb{A}_K)$ be a factorizable Schwartz–Bruhat function, so $f_v \in \mathcal{S}(K_v)$ for every place $v$ and $f_v = \mathbf{1}_{\mathcal{O}_v}$ for all finite places $v$ outside a finite set $S$ containing all archimedean places and all places where $\chi_v$ is ramified or $\mathrm{vol}(\mathcal{O}_v^\times) \ne 1$.

**Theorem (Convergence and Euler product of global Tate integrals).** On the open half-plane $\mathrm{Re}(s) > 1 - \sigma(\chi)$:

1. The global Tate zeta integral

    $$Z(f, \chi, s) = \int_{\mathbb{A}_K^\times} f(x)\,\chi(x)\,\lvert x \rvert_{\mathbb{A}}^s\,d^\times x$$

    converges absolutely and defines a holomorphic function of $s$.
2. For every $s$ in this half-plane, the infinite product of local zeta integrals converges absolutely and satisfies

    $$Z(f, \chi, s) = \prod_v Z_v(f_v, \chi_v, s) = \left(\prod_{v \in S} Z_v(f_v, \chi_v, s)\right) \prod_{v \notin S} \bigl(1 - \chi_v(\varpi_v)\,q_v^{-s}\bigr)^{-1}.$$

3. Consequently, the partial Hecke $L$-function $L^S(s, \chi)$ (the product over $v \notin S$) and the completed $L$-function $\Lambda(s, \chi) = \prod_v L_v(s, \chi_v)$, whose archimedean factors $L_v$ are those of the [completed Hecke $L$-function](../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md) (for $\chi = \chi_0\lvert\cdot\rvert^{\sigma(\chi)}$ with $\chi_0$ unitary, $L_v(s, \chi_v)$ means $L_v(s + \sigma(\chi), \chi_{0,v})$), converge absolutely and are non-vanishing on $\mathrm{Re}(s) > 1 - \sigma(\chi)$.

Boundary condition: absolute convergence requires $\mathrm{Re}(s) + \sigma(\chi) > 1$ because $\sum_{v \notin S} q_v^{-\sigma}$ converges if and only if $\sigma > 1$; at $\sigma = 1$ the Dedekind zeta function of $K$ has a simple pole.

## Depends on

- [Schwartz–Bruhat functions on the adeles](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/schwartz-bruhat.md), for factorizable adelic Schwartz–Bruhat functions
- [Idele class characters](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/hecke-characters/is-idele-class-char.md), for idele class characters $\chi$ on $\mathbb{A}_K^\times / K^\times$
- [Topological idele class group](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/topological-idele-class-group.md), for the topological idele class group
- [Unramified local Tate zeta computation](unramified-local-tate-zeta-computation.md), for evaluating the unramified factors at $v \notin S$
- [Meromorphic continuation of Hecke L-functions](../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md), for the archimedean factors $L_\infty$ (built from $\Gamma_{\mathbb{R}}$ and $\Gamma_{\mathbb{C}}$) of the completed Hecke $L$-function
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for the local factors $L_v$ at the ramified finite places $v \in S$

## Proof depends on

- [Unramified local Tate zeta computation](unramified-local-tate-zeta-computation.md), for the unramified local Euler factor $(1 - \chi_v(\varpi_v) q_v^{-s})^{-1}$
- [Local functional equation of Tate's thesis](local-functional-equation-tate-thesis.md), for absolute convergence of each local integral at $v \in S$
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for Fubini's theorem on restricted direct products of locally compact measure spaces

## Sources

- J. T. Tate, "Fourier analysis in number fields, and Hecke's zeta-functions", in *Algebraic Number Theory*, ed. J. W. S. Cassels and A. Fröhlich, Academic Press, 1967, §4.3–§4.4, Theorem 4.3.1.
- D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in Mathematics 186, Springer, 1999, §7.2, Theorem 7-7 and Proposition 7-8 ([DOI](https://doi.org/10.1007/978-1-4757-3085-2)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §3.1 (Tate's thesis, global zeta integral) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
