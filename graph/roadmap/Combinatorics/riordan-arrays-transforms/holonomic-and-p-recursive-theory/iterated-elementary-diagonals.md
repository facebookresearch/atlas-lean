# The main diagonal by successive elementary diagonals

Let $K$ be a field of characteristic zero, $m\ge 2$ and $F\in K[[x_1,\ldots,x_m]]$. Apply $\Delta_{m-1,m}$ first, then continue in descending order of the first index, ending with $\Delta_{1,2}$. With $x_1$ renamed $t$, the result is the main diagonal:

$$
(\Delta_{1,2}\circ\cdots\circ\Delta_{m-1,m})F
=\sum_{n\ge 0}\bigl([x_1^n\cdots x_m^n]F\bigr)t^n.
$$

Brackets extract a coefficient. There are $m-1$ operations, including just one when $m=2$.

## Depends on

- [Elementary diagonal of a formal power series](elementary-diagonal.md)

## Sources

- J. Bell and D. Smertnig, [*D-finite multivariate series with arithmetic restrictions on their coefficients*](https://doi.org/10.4153/S0008414X22000517), *Canadian Journal of Mathematics* **75** (2023), 1745–1779, §7, complete diagonal formula before Lemma 7.1.
- S. Melczer, [*An Invitation to Analytic Combinatorics: From One to Several Variables*](https://melczer.ca/files/Melczer-SubmittedManuscript.pdf), Springer (2021), September 2020 manuscript, Definition 3.11, p. 102.
