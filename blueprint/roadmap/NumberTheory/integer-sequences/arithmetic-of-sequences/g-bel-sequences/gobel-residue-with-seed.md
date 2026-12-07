# Residue sequence for a general Göbel seed

Fix natural numbers `k`, `l`, `p` and `r`,
and write $\nu_p(m)$ for `padicValNat p m`. Index `0` is the unused value `none`, and index `1`
is `some (l % p ^ r)`.

For $n \ge 2$, if the value at $n-1$ is `none`, the value at $n$ is also `none`. Otherwise,
write `some a` for the value at $n-1$ and let $N$ be the least nonnegative residue of
$(n-1)a+a^k$ modulo $p^{r-\nu_p((n-1)!)}$. If $p^{\nu_p(n)}$ does not divide $N$, the value at
$n$ is `none`. Otherwise it is `some` of the least nonnegative residue of $(N/p^{\nu_p(n)})c$
modulo $p^{r-\nu_p(n!)}$, where $c$ is the modular inverse of $n/p^{\nu_p(n)}$ in that modulus.
The intended range is prime `p` and $n \ge 1$ with $\nu_p(n!) \le r$.

## Sources

- Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1, Appendix A, Definition 21 (after Matsuhira, Matsusaka, and Tsuchida, Definition 9).
