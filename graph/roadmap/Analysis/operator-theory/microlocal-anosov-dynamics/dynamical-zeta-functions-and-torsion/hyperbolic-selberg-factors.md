# Twisted Selberg factors in odd hyperbolic dimension

Let $d=2m+1$ with $m\ge 1$, $G=\mathrm{SO}_0(d,1)$, $K=\mathrm{SO}(d)$ and
$Y=\Gamma\backslash G/K$, where $\Gamma$ is discrete, torsion-free and cocompact.
Use the Cartan decomposition $\mathfrak g=\mathfrak k\oplus\mathfrak p$ of the Lie algebra
of $G$ and an invariant symmetric form $B$ preserved by the Cartan involution, negative
definite on $\mathfrak k$ and positive definite on $\mathfrak p$. Use $B$ on $\mathfrak p$
for the metric. Fix a maximal abelian line $\mathfrak b\subset\mathfrak p$ and a positive
restricted root $\alpha$. Write $\mathfrak n$ and $\overline{\mathfrak n}$ for the root
spaces of $\alpha$ and $-\alpha$, respectively, and $M=\mathrm{SO}(d-1)$ for the centralizer
of $\mathfrak b$ in $K$.

For each nonidentity conjugacy class $[\gamma]$ in $\Gamma$, write a conjugate in $G$
as $h_\gamma=\exp(a_\gamma)k_\gamma^{-1}$ with $a_\gamma\in\mathfrak b$ in the positive
chamber and $k_\gamma\in M$. Let $\ell_\gamma=|a_\gamma|$ be its geodesic length and
$m_\gamma$ its repetition number. Put $W=\mathfrak n\oplus\overline{\mathfrak n}$.
For a finite-dimensional orthogonal representation $\eta$ of $M$ and a finite-dimensional
unitary representation $\rho$ of $\Gamma$, the formal Selberg factor in the complex
variable $s$ is

$$
Z_{\eta,\rho}(s)=\exp\left(-\sum_{[\gamma]\ne[1]}
\frac{\operatorname{tr}\rho(\gamma)\,\operatorname{tr}\eta(k_\gamma^{-1})}
{m_\gamma\,|\det((1-\operatorname{Ad}(h_\gamma))|_W)|^{1/2}}
e^{-s\ell_\gamma}\right).
$$

## Depends on

- [Cartan decomposition, restricted roots and compact centralizer](hyperbolic-cartan-root-data.md)
- [Conjugacy classes, closed geodesic lengths and multiplicities](hyperbolic-conjugacy-length.md)

## Sources

- S. Shen, [*Analytic Torsion and Dynamical Flow: A Survey on the Fried Conjecture*](https://webusers.imj-prg.fr/~shu.shen/publication/SurveyFried.pdf), Progress in Mathematics 338 (2021), §§5.4–5.5, Proposition 5.8, §5.7, (5.85)–(5.87), pp. 273–276 and 281.
