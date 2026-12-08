# Yule model: i.i.d. ages and sizes of genera

This page concerns Yule's 1925 model, a pure-birth process of genera in which species multiply within each genus. It asks how the ages and species numbers of the derived genera present at a fixed time are jointly distributed, and how many genera there are at that time.

**Yule's model.** Species within a genus multiply as a pure-birth (Yule) process $(Y_t)$ with rate $s$ started from one species, and each genus independently founds new genera at rate $g$; the number of genera $(N_t)$ is a Yule process with rate $g$ started from one genus. A newly founded (daughter) genus starts with one species; the mother genus is unaffected. The process starts at time $0$ with one primordial genus, and the derived genera are the genera founded after time $0$. At time $T$, the age $A_i$ of a derived genus is the time elapsed since its founding, and its size $S_i$ is its number of species. $Y_a$ is the number of species at time $a$ of a genus started from one species. $\mathrm{Exp}(g)$ is the exponential distribution with parameter $g$. A sequence of pairs is killed at the first value of $A$ exceeding $T$ when it stops just before the first pair whose first component is larger than $T$.

**Theorem.** At time $T$, the pairs $(A_i, S_i)$, $1 \le i \le N_T - 1$, of ages and species numbers of the derived genera are independent and identically distributed as a pair $(A, S)$ killed at the first value of $A$ exceeding $T$, where $A \sim \mathrm{Exp}(g)$ and $\mathbb P(S = k \mid A = a) = \mathbb P(Y_a = k)$. Hence

$$\mathbb P(S = k,\ A \in da) = g e^{-(g+s)a}\big(1 - e^{-sa}\big)^{k-1}\,da, \qquad a > 0,\ k \ge 1,$$

and $N_T$ is geometric with success probability $e^{-gT}$.

## Proof sketch

Reading the genealogy of genera backward from time $T$, the founding times of extant derived genera are the atoms of a Poisson-like point process, and conditioning on a founding time $T - a$ the genus has evolved for time $a$ independently of everything else, so its size is $Y_a$; the independence of the pairs is the key structural fact behind Yule's 1925 frequency formula.

## Sources

- Amaury Lambert, "Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20230305, <https://doi.org/10.1098/rstb.2023.0305>. Preprint version: arXiv:2409.14536 (2024), Theorem 3.1 and the remark following it (Section 3), <https://doi.org/10.48550/arXiv.2409.14536>.
