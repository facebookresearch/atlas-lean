# Goldfeld's class number criterion

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$ whose $L$-function $L_E(s)$ comes from a cusp form for $\Gamma_0(N)$ (Goldfeld
assumes complex multiplication, or this modularity), and suppose that $L_E(s)$ has a zero of order $g$ at $s = 1$. Then for every real
primitive Dirichlet character $\chi \pmod d$ with $\gcd(d, N) = 1$ and $d$ larger than an explicit double exponential in $N$ and $g$,
$L(1, \chi)$ is bounded below by an effectively computable constant times a power of $\log d$ with exponent $g - \mu - 1$, up to a
factor smaller than any power of $\log d$, where $\mu \in \{1, 2\}$ is chosen with $\chi(-N) = (-1)^{g - \mu}$; the constants are
independent of $g$, $N$ and $d$. For $g \ge 3$ this gives, through the class number formula, an effective lower bound for the class
number $h(-d)$ tending to infinity with $d$.

This is Goldfeld's Theorem 1 (1976). [Oesterlé's form of Goldfeld's criterion](goldfeld-oesterle-class-number-criterion.md) is the simplified, effective form of
the method used for the effective class number bounds.

## Expansion

This node is still to be broken down, and its statement still has to be made exact. A good expansion states and links:

- the exact inequality of Goldfeld's Theorem 1 (p. 624), quoted under Sources, as the statement;
- the reduction to [Oesterlé's form of Goldfeld's criterion](goldfeld-oesterle-class-number-criterion.md) through
  [the conditions satisfied by newforms vanishing to order at least three](../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions.md), Oesterlé's §4,
  for the case of a weight-two newform;
- the relation between $L(1, \chi)$ and $h(-d)$ (Dirichlet's class number formula).

## Depends on

- [Oesterlé's form of Goldfeld's class number criterion](goldfeld-oesterle-class-number-criterion.md), as its effective form

## Sources

- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 1 (p. 624), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/): « Let $E$ be an elliptic curve over $\mathbb{Q}$ with conductor $N$. If $E$ has complex multiplication and the $L$-function associated to $E$ has a zero of order $g$ at $s = 1$, then for any real primitive Dirichlet character $\chi \pmod d$ with $(d, N) = 1$ and $d > \exp\exp(c_1 N g^3)$, we have $L(1, \chi) > \frac{c_2}{g^{4g} N^{13}} \cdot \frac{(\log d)^{g - \mu - 1} \exp\bigl(-21 g^{1/2} (\log \log d)^{1/2}\bigr)}{\sqrt d}$, where $\mu = 1$ or $2$ is suitably chosen so that $\chi(-N) = (-1)^{g - \mu}$, and the constants $c_1, c_2 > 0$ can be effectively computed and are independent of $g$, $N$ and $d$ », and « Theorem 1 is also true for elliptic curves $E$ without complex multiplication provided $L_E(s)$ comes from a cusp form of $\Gamma_0(N)$ as conjectured by Weil ».
- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2 and Théorème 2 (pp. 312–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/), for the simplified form.
