# Primitive Dirichlet L-functions have no zero of real part greater than 1/2

The statement that for every primitive Dirichlet character $\chi$ and every complex number $s$ with
$\operatorname{Re} s > 1/2$, $L(s, \chi) \ne 0$; for the trivial character modulo $1$, whose
L-function is the Riemann zeta function, the pole $s = 1$ is excluded.

The statement follows from a window bound, treating one primitive character $\psi$ at a time, together with the family $K_\psi$ of the
primitive characters that induce the powers of $\psi$. It applies the
[criterion on windows](zeros-of-dirichlet-l-functions/zero-free-half-planes-from-chebyshev-bounds-on-windows.md) to $K_\psi$, with
weight $1$ for the trivial character modulo $1$ and weight $1/(3o + 1)$ for the other characters,
where $o$ is the order of $\psi$. The hypothesis of the criterion, for every exponent
$\theta \in (1/2, 1)$ and on windows $[Y, Y^{3/2}]$, is the
[window bound for these weighted Chebyshev sums](../../distribution-of-primes/primes-in-progressions/chebyshev-window-bounds-for-cyclic-character-families.md).
That bound is the statement of its own page, whose outline derives it from Green's description of the cuspidal characters of
$\mathrm{GL}_n(\mathbb{F}_p)$, a window bound for Tate–Shafarevich groups of Tate twists over subfields
of cyclotomic fields, and the definite-side hypotheses, through intermediate statements about
families of auxiliary number fields. Assuming that bound, the criterion gives
$L(s, \chi) \ne 0$ for $\chi \in K_\psi$ and $\operatorname{Re} s > \theta$, for every
$\theta > 1/2$, and in particular for $\chi = \psi$.

## Remarks

**The source's claims beyond the statement above.** Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and its extension to general classes of L-functions, is probably the most important open problem in pure mathematics today." In an untitled, undated announcement (unrefereed; PDF created 20 November 2026), Levent Alpöge writes: "I believe I have, working with Claude, discovered a proof of the Riemann Hypothesis. In fact, the method easily extends much further, resolving the so-called Generalized Riemann Hypothesis". He adds: "I decided to only present Lean." Andrew Sutherland's record "Verification files for the Lean proof of the Riemann Hypothesis" (page last updated 27 November 2026) lists, among five theorems given "exactly as they appear in the challenge file, which imports only Mathlib", `LFunction_eq_zero_re_of_isPrimitive`, "the form in which the Generalized Riemann Hypothesis for Dirichlet L-functions is usually stated", and adds: "'GRH' here means Dirichlet L-functions: all moduli and all characters. Dedekind zeta functions, Hecke L-functions and automorphic L-functions in general are not among the statements that were checked."

## Depends on

- [Dirichlet character of a given modulus](conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md), for Dirichlet characters, of a positive modulus
- [Primitive characters at divisor levels](conductors-and-primitive-dirichlet-characters/primitive-inducer.md), for primitive characters, those whose conductor is their level: the case $d = m$ of a primitive inducer
- [Meromorphic continuation of Hecke L-functions](hecke-l-function-meromorphic-continuation.md), for the continued $L$-functions of the primitive characters other than the trivial character modulo $1$, on $\operatorname{Re} s > 1/2$, and, in its case $K = \mathbb{Q}$, $\chi = 1$, $\tau = 0$, for $\zeta$, the $L$-function of the trivial character modulo $1$, holomorphic on $\mathbb{C}$ except for a simple pole at $s = 1$

## Proof depends on

- [Zero-free half-planes from one-sided bounds for weighted Chebyshev sums on windows](zeros-of-dirichlet-l-functions/zero-free-half-planes-from-chebyshev-bounds-on-windows.md), for the step from the window bounds to the zero-free half-plane, applied to the families $K_\psi$
- [Window bounds for weighted Chebyshev sums of cyclic families of characters](../../distribution-of-primes/primes-in-progressions/chebyshev-window-bounds-for-cyclic-character-families.md), for the window bounds, which it derives from Green's description, the window bound for Tate–Shafarevich groups and the definite-side hypotheses

## Sources

- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- L. Alpöge, untitled, undated announcement (unrefereed), [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf), archived at [web.archive.org/web/20261120141958/…/remark.pdf](https://web.archive.org/web/20261120141958/https://alpo.ge/remark.pdf) (PDF created 20 November 2026; SHA-256 3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d).
- A. Sutherland, Verification files for the Lean proof of the Riemann Hypothesis, https://math.mit.edu/~drew/grh/, page last updated 2026-11-27 17:27 UTC (challenge export sha256 bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9).
