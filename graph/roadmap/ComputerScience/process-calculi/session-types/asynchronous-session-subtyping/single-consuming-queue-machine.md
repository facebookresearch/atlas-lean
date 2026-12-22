# Single-consuming queue machine

A deterministic queue machine consists of a finite state set $Q$, a finite queue alphabet $\Gamma$, an input alphabet $\Sigma\subseteq\Gamma$, a marker $\#\in\Gamma\setminus\Sigma$, an initial state $s\in Q$, and a total transition function $\delta:Q\times\Gamma\to Q\times\Gamma^*$. Here $\Gamma^*$ is the set of finite words over $\Gamma$, including the empty word $\varepsilon$. If $\delta(q,a)=(r,v)$, the configuration $(q,au)$ steps to $(r,uv)$ for every $u\in\Gamma^*$. An empty queue admits no step; the run on $x\in\Sigma^*$ begins at $(s,x\#)$ and terminates if it reaches an empty queue.

The machine is **single consuming** if, whenever $\delta(q,a)=(r,\varepsilon)$ for $q,r\in Q$ and $a\in\Gamma$, the word component of $\delta(r,b)$ is nonempty for every $b\in\Gamma$. This condition applies to the entire transition table, including states unreachable from $s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between decidability and undecidability of asynchronous session subtyping", Theoretical Computer Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3, Definition 4.7.
