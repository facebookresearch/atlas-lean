# Character-sum formula for the septic trace count

Use $q=p^r$, $K$, $L$, $T$, $(a,b,c)$, and $m$ as in the prescribed power-trace count $N(m)$. For $u\in K$, set $v=\sum_{j=0}^{r-1}u^{p^j}\in\mathbb F_p$ and $\psi(u)=\exp(2\pi i\widetilde v/p)$, where $\widetilde v\in\{0,\ldots,p-1\}$ represents $v$. For a positive integer $d$, let $\varphi(d)$ count the integers in $\{1,\ldots,d\}$ coprime to $d$, and let $\mu(d)$ be zero if a prime square divides $d$ and otherwise be $(-1)$ raised to the number of distinct prime factors of $d$. Then

$$q^3 N(m)=\frac{\varphi(m)}{m}\sum_{d\mid m}\frac{\mu(d)}{\varphi(d)}\sum_{\operatorname{ord}(\chi)=d}\sum_{(t_1,t_2,t_3)\in K^3}\sum_{x\in L^\times}\chi(x)\,\psi\bigl(T(t_1x+t_2x^2+t_3x^3)-t_1a-t_2b-t_3c\bigr).$$

Here the character sum ranges over group homomorphisms $\chi:L^\times\to\mathbb C^\times$ of exact order $d$: $d$ is the least positive integer with $\chi(x)^d=1$ for every $x\in L^\times$.

## Depends on

- [The septics' prescribed power-trace count](septic-prescribed-trace-count.md)

## Proof depends on

None.

## Sources

- Donald Mills, *Existence of primitive polynomials with three coefficients prescribed*, *JP Journal of Algebra, Number Theory and Applications* 4 (2004), no. 1, 1–22; arXiv:math/0305383v1, §3, pp. 5–6, equations (10)–(11) derived from Lemmas 3.1 and 3.2.
