# The Blum–Kalai–Wasserman algorithm for learning parity with noise

For every constant noise rate $\eta<1/2$, parities on $\{0,1\}^k$ under the uniform distribution with random classification noise can be learned with $2^{O(k/\log k)}$ examples and time, by cancelling blocks of coordinates so that a basis vector becomes a sum of few examples, without looking at their labels.

In the *length-$k$ parity problem* with noise rate $\eta\in[0,1/2)$, each example $(x,\ell)$ has $x$ uniform in $\{0,1\}^k$ and $\ell=x\cdot c \bmod 2$ flipped independently with probability $\eta$, for an unknown $c\in\{0,1\}^k$; examples are independent.

**Theorem.** For every constant $\eta<1/2$ there is an algorithm that, using $2^{O(k/\log k)}$ examples and total time $2^{O(k/\log k)}$, outputs $c$ except with probability exponentially small in $k$.

**Noise accumulation.** If $(x_1,\ell_1),\dots,(x_s,\ell_s)$ are noisy examples, then $\ell_1+\dots+\ell_s=(x_1+\dots+x_s)\cdot c$ with probability $\frac12+\frac12(1-2\eta)^s$.

**One batch.** Let $a=\max(1,\lceil\frac12\log_2k\rceil)$ and $b=\lceil k/a\rceil$ (the source takes $a=\frac12\log_2k$, $b=2k/\log_2k$), and split the $k$ coordinates into $a$ consecutive blocks of sizes $b_1,\dots,b_a$ with $1\le b_j\le b$; examples stay uniform on $\{0,1\}^k$. Let $V_i$ be the vectors whose last $i$ blocks vanish; an *$i$-sample of size $t$* is a set of $t$ vectors independent and uniform on $V_i$. Draw $a2^b$ fresh examples (a $0$-sample) and apply $a-1$ times the step: partition the current vectors by their values on the next block to be eliminated; in each nonempty class choose one vector uniformly at random, using fresh coins independent of everything else, add it to each of the other vectors of the class, and discard it. Each step turns an $i$-sample of size $t$ into an $(i+1)$-sample of size at least $t-2^b$, so the result is an $(a-1)$-sample of size at least $2^b$, each vector being the sum of at most $2^{a-1}$ original examples, formed without examining labels. The batch is a *hit* if $(1,0,\dots,0)$ occurs among these vectors; since $V_{a-1}$ has $2^{b_1}\le2^b$ elements, a batch is a hit with probability at least $1-(1-2^{-b_1})^{2^b}\ge1-1/e$. A hit yields one estimate of $c_1$, the sum of the labels of one such vector, correct with probability at least $p_0=\frac12+\frac12(1-2\eta)^{2^{a-1}}$.

**Budget.** Put $\delta=p_0-\frac12$ and $T=\lceil k/\delta^2\rceil$. Run $R=4T$ independent batches; if fewer than $T$ are hits, output an arbitrary guess (failure); otherwise take the majority of the estimates from the first $T$ hits as $c_1$. Cyclic shifts of the coordinates give the other bits.

## Remarks

The source's claims beyond the statement above. For $k=O(\log n\log\log n)$ the running time is polynomial in $n$, so parities on the first $O(\log n\log\log n)$ bits are learnable with random classification noise although they are not learnable in Kearns's statistical query model (Blum, Kalai and Wasserman, Sections 2.2 and 3.1).

## Sources

- Avrim Blum, Adam Kalai, Hal Wasserman, "Noise-tolerant learning, the parity problem, and the statistical query model", Journal of the ACM 50(4):506–519, 2003; numbers from the preprint arXiv:cs/0010022v1: Section 3.1, Theorem 2, Lemma 3, Definition 2 and Lemma 4, and Section 2 for the statistical-query consequence.
