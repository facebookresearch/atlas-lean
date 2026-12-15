# Normalized cyclic covers

Let $X$ be a nonsingular variety over an algebraically closed field $k$, $\mathcal{L}$ an invertible
sheaf, $N \ge 1$ an integer and $D = \sum_{j=1}^r \alpha_j D_j$ an effective divisor with
$\mathcal{L}^N = \mathcal{O}_X(D)$, with the sheaves $\mathcal{L}^{(i)} = \mathcal{L}^i(-[\frac{i}{N}
D])$ of [rounded-down twists](integral-parts-and-the-sheaves-l-i.md). Let $s \in H^0(X, \mathcal{L}^N)$
be a section with zero divisor $D$.

Through the dual map $s^\vee \colon \mathcal{L}^{-N} \to \mathcal{O}_X$, the module $\mathcal{A}' =
\bigoplus_{i=0}^{N-1} \mathcal{L}^{-i}$ becomes an $\mathcal{O}_X$-algebra: the quotient of
$\bigoplus_{i \ge 0} \mathcal{L}^{-i}$ by the ideal generated, locally, by the elements $s^\vee(l) -
l$ with $l$ a local section of $\mathcal{L}^{-N}$. Put $\pi' \colon Y' = \mathbf{Spec}_X(\mathcal{A}')
\to X$, and let $\pi \colon Y \to X$ be the normalization of $Y'$: each irreducible component of $Y'$
is normalized in its own function field, and $Y$ is the disjoint union of the results. This $Y$ is
the **cyclic cover defined by the $N$-th root of $s$**.

1. Up to isomorphism over $X$, $Y$ is characterized by three properties: it is finite over $X$, it is
   normal, and $\pi_* \mathcal{O}_Y$ receives a map of $\mathcal{O}_X$-algebras from $\mathcal{A}'$
   that is bijective over some dense open subset of $X$.
2. The direct sum $\mathcal{A} = \bigoplus_{i=0}^{N-1} \mathcal{L}^{(i)\,-1}$ carries a structure of
   $\mathcal{O}_X$-algebra for which the map $\varphi \colon \mathcal{A}' \to \mathcal{A}$, built from
   the inclusions $\mathcal{L}^{-i} \subseteq \mathcal{L}^{(i)\,-1} = \mathcal{L}^{-i}([\frac{i}{N}
   D])$, is multiplicative.
3. When the characteristic of $k$ does not divide $N$, one has $\pi_* \mathcal{O}_Y = \mathcal{A}$,
   so that $Y = \mathbf{Spec}_X(\mathcal{A})$.
4. Under the same assumption, choose a primitive $N$-th root of unity $e$ in $k$. Multiplying local
   sections of $\mathcal{L}^{(i)\,-1}$ by $e^i$ defines an $\mathcal{O}_X$-algebra automorphism
   $\sigma$ of $\mathcal{A}$; it generates a group $G$ of order $N$, which therefore acts on $Y$ over
   $X$. The quotient $Y / G$ is $X$, and the summands $\mathcal{L}^{(i)\,-1}$ of $\pi_*
   \mathcal{O}_Y$ are its eigensheaves under $G$.
5. **Local structure.** Suppose that $X = \operatorname{Spec} B$, that $D = \alpha_1 D_1$ with
   $\alpha_1 \ge 0$ and $D_1$ nonsingular with equation $f_1 \in B$, that trivializations
   $\mathcal{L}^i \cong \mathcal{O}_X$ are chosen under which $s$ corresponds to $f = u
   f_1^{\alpha_1}$ for a unit $u \in B^\times$, and that $N$ is prime to the characteristic of $k$;
   then $\mathcal{A}' = B[t]/(t^N - f)$ and $\mathcal{A} = \bigoplus_{i=0}^{N-1} B \, t^i
   f_1^{-[i\alpha_1/N]}$. In this situation:
   - $\operatorname{Spec} \mathcal{A}$ is a nonsingular scheme, finite over $\operatorname{Spec} B$;
   - for $\alpha_1 = 0$ the morphism $\operatorname{Spec} \mathcal{A} \to \operatorname{Spec} B$ is
     étale;
   - for $\alpha_1$ prime to $N$, some element $g \in \mathcal{A}$ is a local equation of $\Delta_1
     = (\pi^* D_1)_{\mathrm{red}}$ and satisfies $g^N = u^a f_1$ for an integer $a \ge 0$;
   - for any divisor $\Gamma$ on $\operatorname{Spec} B$ with $D + \Gamma$ of normal crossings, the
     pull-back $\pi^*(D + \Gamma)$ again has only normal crossings.

## Depends on

- [Rounding down Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for the
  sheaves $\mathcal{L}^{(i)}$

## Proof depends on

- [Rounding down Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for the
  inequality $[\frac{i}{N} D] + [\frac{j}{N} D] \le [\frac{i+j}{N} D]$ behind the multiplication of
  $\mathcal{A}$
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  the local parameters along the nonsingular divisor $D_1$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): 3.5–3.9, Claims 3.10 and 3.12 and Corollary 3.11 with
  their proofs, and Claim 3.13 with its proof, pp. 22–27.
