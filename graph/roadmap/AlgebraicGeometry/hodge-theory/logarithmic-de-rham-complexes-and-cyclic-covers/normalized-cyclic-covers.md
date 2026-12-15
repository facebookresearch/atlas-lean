# Normalized cyclic covers

Let $X$ be a nonsingular variety over an algebraically closed field $k$, $\mathcal{L}$ an invertible
sheaf, $N \ge 1$ an integer and $D = \sum_{j=1}^r \alpha_j D_j$ an effective divisor with
$\mathcal{L}^N = \mathcal{O}_X(D)$, with the sheaves $\mathcal{L}^{(i)} = \mathcal{L}^i(-[\frac{i}{N}
D])$ of [integral parts](integral-parts-and-the-sheaves-l-i.md). Let $s \in H^0(X, \mathcal{L}^N)$
be a section with zero divisor $D$.

The dual $s^\vee \colon \mathcal{L}^{-N} \to \mathcal{O}_X$ makes $\mathcal{A}' =
\bigoplus_{i=0}^{N-1} \mathcal{L}^{-i}$ an $\mathcal{O}_X$-algebra: it is the quotient of
$\bigoplus_{i \ge 0} \mathcal{L}^{-i}$ by the ideal generated locally by the $s^\vee(l) - l$ for local
sections $l$ of $\mathcal{L}^{-N}$. Let $\pi' \colon Y' = \mathbf{Spec}_X(\mathcal{A}') \to X$, and
let $\pi \colon Y \to X$ be its normalization, that is, the disjoint union of the normalizations of
the components of $Y'$ in their function fields. This $Y$ is the **cyclic cover obtained by taking
the $N$-th root of $s$**.

1. $Y$ is determined by three properties: $\pi$ is finite, $Y$ is normal, and there is a morphism
   of $\mathcal{O}_X$-algebras $\mathcal{A}' \to \pi_* \mathcal{O}_Y$ that is an isomorphism over a
   dense open subscheme of $X$.
2. $\mathcal{A} = \bigoplus_{i=0}^{N-1} \mathcal{L}^{(i)\,-1}$ has the structure of an
   $\mathcal{O}_X$-algebra for which the map $\varphi \colon \mathcal{A}' \to \mathcal{A}$ given by
   the inclusions $\mathcal{L}^{-i} \subseteq \mathcal{L}^{(i)\,-1} = \mathcal{L}^{-i}([\frac{i}{N}
   D])$ is a homomorphism of algebras.
3. If $N$ is prime to the characteristic of $k$, then $\mathcal{A} = \pi_* \mathcal{O}_Y$, that is,
   $Y = \mathbf{Spec}_X(\mathcal{A})$.
4. In that case, fix a primitive $N$-th root of unity $e \in k$. The cyclic group $G = \langle
   \sigma \rangle$ of order $N$ acts on $\mathcal{A}$ by $\mathcal{O}_X$-algebra automorphisms,
   $\sigma$ acting on $\mathcal{L}^{(i)\,-1}$ as multiplication by $e^i$, hence on $Y$ over $X$;
   $Y / G = X$, and $\pi_* \mathcal{O}_Y = \bigoplus_{i=0}^{N-1} \mathcal{L}^{(i)\,-1}$ is the
   decomposition into eigensheaves.
5. **Local structure.** Let $X = \operatorname{Spec} B$ be affine, let $D = \alpha_1 D_1$ with $D_1$
   nonsingular, the zero set of $f_1 \in B$, and $\alpha_1 \ge 0$, fix isomorphisms $\mathcal{L}^i
   \cong \mathcal{O}_X$ under which $s$ becomes $f = u f_1^{\alpha_1}$ with $u \in B^\times$, so that
   $\mathcal{A}' = B[t]/(t^N - f)$ and $\mathcal{A} = \bigoplus_{i=0}^{N-1} B \, t^i
   f_1^{-[i\alpha_1/N]}$, and assume $N$ prime to the characteristic of $k$. Then:
   - $\operatorname{Spec} \mathcal{A}$ is nonsingular and finite over $\operatorname{Spec} B$;
   - if $\alpha_1 = 0$, then $\operatorname{Spec} \mathcal{A} \to \operatorname{Spec} B$ is étale;
   - if $\alpha_1$ is prime to $N$, there is $g \in \mathcal{A}$ defining $\Delta_1 = (\pi^*
     D_1)_{\mathrm{red}}$ with $g^N = u^a f_1$ for some integer $a \ge 0$;
   - if $\Gamma$ is a divisor on $\operatorname{Spec} B$ such that $D + \Gamma$ has normal
     crossings, then $\pi^*(D + \Gamma)$ has normal crossings.

## Depends on

- [Integral parts of Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for
  the sheaves $\mathcal{L}^{(i)}$

## Proof depends on

- [Integral parts of Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for
  the inequality $[\frac{i}{N} D] + [\frac{j}{N} D] \le [\frac{i+j}{N} D]$ behind the multiplication
  of $\mathcal{A}$
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  the local parameters along the nonsingular divisor $D_1$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): 3.5–3.9, Claims 3.10 and 3.12 and Corollary 3.11 with
  their proofs, and Claim 3.13 with its proof, pp. 22–27.
