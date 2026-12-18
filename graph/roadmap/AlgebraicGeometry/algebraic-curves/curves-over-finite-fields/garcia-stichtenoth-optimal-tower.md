# Garcia–Stichtenoth asymptotically optimal tower of function fields

Over $\mathbb{F}_{q^2}$, the explicit Artin–Schreier tower $F_{n+1} = F_n(x_{n+1})$ with $x_{n+1}^q + x_{n+1} = x_n^q / (x_n^{q-1} + 1)$ attains the Drinfeld–Vlăduț bound $\lim_{n \to \infty} N(F_n)/g(F_n) = q - 1$, proving $A(q^2) = q - 1$.

Let $q$ be a prime power and consider the sequence of algebraic function fields $\mathcal{T} = (F_1, F_2, \dots)$ over $\mathbb{F}_{q^2}$ defined recursively by $F_1 = \mathbb{F}_{q^2}(x_1)$ and, for every $n \ge 1$,

$$
F_{n+1} = F_n(x_{n+1}), \qquad x_{n+1}^q + x_{n+1} = \frac{x_n^q}{x_n^{q-1} + 1}.
$$

Then for every $n \ge 1$, $F_n / \mathbb{F}_{q^2}$ is a function field with full constant field $\mathbb{F}_{q^2}$, degree $[F_{n+1} : F_n] = q$, genus

$$
g(F_n) = \begin{cases} (q^{n/2} - 1)^2 & \text{if } n \text{ is even,} \\ (q^{(n+1)/2} - 1)(q^{(n-1)/2} - 1) & \text{if } n \text{ is odd,} \end{cases}
$$

and number of rational places $N(F_n) \ge (q^2 - q) q^{n-1} + 1$. Consequently,

$$
\lim_{n \to \infty} \frac{N(F_n)}{g(F_n)} = q - 1,
$$

which matches the Drinfeld–Vlăduț upper bound $A(q^2) \le q - 1$ and proves $A(q^2) = q - 1$ for every prime power $q$.

## Depends on

- [Drinfeld–Vlăduț asymptotic bound](drinfeld-vladut-bound.md)

## Proof depends on

- [Drinfeld–Vlăduț asymptotic bound](drinfeld-vladut-bound.md)

## Expansion

Break down into: (1) wild ramification locus and Hurwitz genus formula for Artin–Schreier extensions of degree $q$; (2) invariance of the finite ramification locus across the recursive tower; (3) exact recursive computation of $g(F_n)$ and complete splitting of all places with $x_1 = \alpha \in \mathbb{F}_{q^2} \setminus \{\beta : \beta^{q-1} = -1\}$.

## Sources

- A. Garcia and H. Stichtenoth, "On the asymptotic behaviour of some towers of function fields over finite fields", *Journal of Number Theory* **61** (1996), 248–273, [doi:10.1006/jnth.1996.0147](https://doi.org/10.1006/jnth.1996.0147), Theorem 3.1.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, [doi:10.1007/978-3-540-76878-4](https://doi.org/10.1007/978-3-540-76878-4), Section 7.4, Theorem 7.4.10.
