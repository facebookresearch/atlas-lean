# Canonizing a word followed by zeros

Words are written most significant digit first.
Let $w$ and $v$ be words of natural numbers such that running at most $n$ steps of the canonization procedure on $w$ yields $v$. Then for every $k$, running at most $n$ steps
of the canonization procedure on $w 0^k$ ($w$ followed by $k$ zeros) yields $v 0^k$.

## Sources

- Eric Chen, Adam Ge, Andrew Kalashnikov, Ella Kim, Evin Liang, Mira Lubashev, Matthew Qian, Rohith Raghavan, Benjamin Taycher, Samuel Wang and Tanya Khovanova, *Generalizing the Wythoff Array and Other Fibonacci Facts to Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4, Corollary 17 (`jis-2025-25.5.4-cor-17`), https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.html

The source assumes $w$ has a digit at least $2$ and $v$ is canonical (digits in $\{0, 1\}$ with no $111$); the general commutation for any successful run is derived here.
