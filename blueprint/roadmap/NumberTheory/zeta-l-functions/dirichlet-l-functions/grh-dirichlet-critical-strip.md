# Generalized Riemann hypothesis for Dirichlet L-functions, critical-strip form

The statement that, for every Dirichlet character $\chi$, primitive or not, every zero $\rho$ of $L(s, \chi)$ with
$0 < \operatorname{Re} \rho < 1$ has $\operatorname{Re} \rho = 1/2$.

Here $L(s, \chi)$ is the meromorphic continuation of $\sum_{n \ge 1} \chi(n) n^{-s}$. When $\chi$ is
imprimitive, $L(s, \chi)$ is the L-function of its primitive inducing character $\chi^*$ times a
finite product of factors $1 - \chi^*(p) p^{-s}$, whose zeros lie on the line
$\operatorname{Re} s = 0$, outside the strip.

The statement follows from the half-plane form, which excludes the zeros of real part greater than $1/2$. A zero $\rho$ of $L(\cdot, \chi)$ with
$0 < \operatorname{Re} \rho < 1/2$ is a zero of $L(\cdot, \chi^*)$. Write $q^*$ for the conductor
and $\mathfrak a \in \{0, 1\}$ for the parity of $\chi^*$, and
$\Lambda(s, \chi^*) = (q^*/\pi)^{(s + \mathfrak a)/2} \Gamma\bigl((s + \mathfrak a)/2\bigr) L(s, \chi^*)$
for its completed L-function. The functional equation of the primitive character $\chi^*$ gives
$\Lambda(1 - s, \overline{\chi^*})$ as $\Lambda(s, \chi^*)$ times a factor of absolute value $1$,
and the Gamma factors are finite and non-zero for real parts in $(0, 1)$. So $1 - \rho$ is a zero
of $L(\cdot, \overline{\chi^*})$, of real part greater than $1/2$, which the half-plane form
excludes.

## Remarks

**The source's claims beyond the statement above.** Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and its extension to general classes of L-functions, is probably the most important open problem in pure mathematics today." In an untitled, undated announcement (unrefereed; PDF created 20 November 2026), Levent Alpöge writes: "I believe I have, working with Claude, discovered a proof of the Riemann Hypothesis. In fact, the method easily extends much further, resolving the so-called Generalized Riemann Hypothesis". He adds: "I decided to only present Lean." Andrew Sutherland's record "Verification files for the Lean proof of the Riemann Hypothesis" (page last updated 27 November 2026) lists, among five theorems given "exactly as they appear in the challenge file, which imports only Mathlib", `LFunction_eq_zero_re_of_isPrimitive`, "the form in which the Generalized Riemann Hypothesis for Dirichlet L-functions is usually stated", and adds: "'GRH' here means Dirichlet L-functions: all moduli and all characters. Dedekind zeta functions, Hecke L-functions and automorphic L-functions in general are not among the statements that were checked."

## Proof depends on

- [Generalized Riemann hypothesis for Dirichlet L-functions, half-plane form](grh-dirichlet-half-plane.md)

## Sources

- T. Tao, *254A, Notes 2: Complex-analytic multiplicative number theory* (2014), Conjecture 47 (the generalised Riemann hypothesis in its half-plane form) and Exercise 52 (primitive inducing characters), <https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/>.
- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- L. Alpöge, untitled, undated announcement (unrefereed), [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf), archived at [web.archive.org/web/20261120141958/…/remark.pdf](https://web.archive.org/web/20261120141958/https://alpo.ge/remark.pdf) (PDF created 20 November 2026; SHA-256 3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d).
- A. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis, https://math.mit.edu/~drew/grh/, page last updated 2026-11-27 17:27 UTC (challenge export sha256 bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9), archived at https://web.archive.org/web/20261128173007/https://math.mit.edu/~drew/grh/.
