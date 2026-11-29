# Counting information between successive visits

Let $T$ preserve an **ergodic** probability $\mu$, and let $A$ be measurable with $a=\mu(A)>0$. Write $S$ for the first positive return map on $A$, with probability $\mu_A=\mu(\,\cdot\,\cap A)/a$. The induced map preserves this law and is ergodic: shifting the list of visits by one changes a visit count by at most one at each end, and Birkhoff frequencies on $A$ are ambient frequencies divided by $a$. The clock below is the number of visits, not elapsed ambient time.

## Expansion

- For a finite partition $P$ refining $\{A,A^c\}$, record at a visit the entire $P$-word **including both endpoints** up to the next visit. The resulting countable partition $W$ has finite entropy: the $n$th visit time $R_n$ satisfies $R_n/n\to 1/a$ by ambient visit frequencies. Induced Birkhoff for $r\wedge M$ bounds its mean by this limit; monotone convergence gives integrability and a second application to $r$ gives mean $1/a$. Thus $H(r)\le (\ln 2)\mathbb E_{\mu_A}r$ by comparison with the probability weights $2^{-j}$ on positive integers. Given $r$, there are at most $|P|^{r+1}$ words. A block of $n$ such records is exactly one ambient word through the $n$th return $R_n$, with common endpoints read only once; it lies in $A$, so its probability under $\mu_A$ is the ambient cylinder mass divided by $a$.
- Prove $h_{\mu_A}(S,W)=h_\mu(T,P)/a$. Birkhoff gives $R_n/n\to1/a$. The finite-alphabet Shannon–McMillan–Breiman theorem for $P$ gives the almost-sure limit of minus the log of the return-block mass divided by $n$, by taking ambient word lengths $R_n+1$. To identify it with the rate of $W$, truncate the word alphabet to a finite partition $V$ by merging its tail. The difference of the two $n$-block informations is nonnegative and its mean divided by $n$ is at most $H(W\mid V)$. This tends to zero under successive truncations. Finite-alphabet convergence in $L^1$ for $V$ therefore identifies the limit with the supremum of the truncated rates, without assuming a finite return alphabet.
- Deduce $a\,h_{\mu_A}(S)=h_\mu(T)$: the truncations have rates bounded by $h_{\mu_A}(S)$, and every ambient observation can be refined to mark $A$. Conversely, extend any finite partition of $A$ by the complement; its return words determine the initial visit label, so its induced rate is bounded by the return-word rate. Ergodicity here ensures that $A$ sweeps the space. Without a sweep condition the formula can fail even for an automorphism: put equal masses on a fixed point and a bilateral fair-coin shift, and take just the point as $A$. Its return rate is zero while the ambient entropy is $(\ln 2)/2$.

## Depends on

- [Partition rate and system entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Recurrence on the observation set](../ae-frequently-mem-of-mem.md)

## Proof depends on

- [Time averages in an ergodic probability space](../birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Almost-sure and mean convergence of finite-name information](information-in-orbit-names.md)
- [Invariant mixtures](powers-products-and-mixtures.md)
- [Two-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §1.2, Theorem 1.2, pp. 33–34; E.17 and its solution, pp. 67–68, 74–76; E.38, p. 139 (the exercise omits the sweep condition).
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §10.5, Theorem 10.5.1 and its proof, pp. 89–91 (finite-alphabet block information, converted to nats). The visit-word and truncation arguments above use this finite-alphabet result.
- B. Forghani, [*Asymptotic entropy of transformed random walks*](https://arxiv.org/abs/1410.0457), 2014, Theorem 2.3, p. 6 (statement for an ergodic transformation, not the random-walk formula).
