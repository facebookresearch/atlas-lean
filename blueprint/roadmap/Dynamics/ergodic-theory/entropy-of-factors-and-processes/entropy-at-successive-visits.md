# Counting information between successive visits

Let $T$ preserve a probability $\mu$, and let $A$ be measurable with $a=\mu(A)>0$. Write $S$ for the first positive return map on $A$, with probability $\mu_A=\mu(\,\cdot\,\cap A)/a$. First suppose $\mu$ is ergodic. The induced map preserves this law and is ergodic: shifting the list of visits by one changes a visit count by at most one at each end, and Birkhoff frequencies on $A$ are ambient frequencies divided by $a$. The clock below is the number of visits, not elapsed ambient time. On a standard Borel space the same computation can be made component by component without ergodicity or invertibility.

## Expansion

- For a finite partition $P$ refining $\{A,A^c\}$, record at a visit the entire $P$-word **including both endpoints** up to the next visit. The resulting countable partition $W$ has finite entropy: the $n$th visit time $R_n$ satisfies $R_n/n\to 1/a$ by ambient visit frequencies. Induced Birkhoff for $r\wedge M$ bounds its mean by this limit; monotone convergence gives integrability and a second application to $r$ gives mean $1/a$. Thus $H(r)\le (\ln 2)\mathbb E_{\mu_A}r$ by comparison with the probability weights $2^{-j}$ on positive integers. Given $r$, there are at most $|P|^{r+1}$ words. A block of $n$ such records is exactly one ambient word through the $n$th return $R_n$, with common endpoints read only once; it lies in $A$, so its probability under $\mu_A$ is the ambient cylinder mass divided by $a$.
- Prove $h_{\mu_A}(S,W)=h_\mu(T,P)/a$. Birkhoff gives $R_n/n\to1/a$. The finite-alphabet Shannon–McMillan–Breiman theorem for $P$ gives the almost-sure limit of minus the log of the return-block mass divided by $n$, by taking ambient word lengths $R_n+1$. To identify it with the rate of $W$, truncate the word alphabet to a finite partition $V$ by merging its tail. The difference of the two $n$-block informations is nonnegative and its mean divided by $n$ is at most $H(W\mid V)$. This tends to zero under successive truncations. Finite-alphabet convergence in $L^1$ for $V$ therefore identifies the limit with the supremum of the truncated rates, without assuming a finite return alphabet.
- Deduce $a\,h_{\mu_A}(S)=h_\mu(T)$: the truncations have rates bounded by $h_{\mu_A}(S)$, and every ambient observation can be refined to mark $A$. Conversely, extend any finite partition of $A$ by the complement; its return words determine the initial visit label, so its induced rate is bounded by the return-word rate. For a probability-preserving Borel endomorphism of a standard Borel space and Borel $A$, prove the component form: if $\mu=\int\mu_e\,d\eta(e)$ is the ergodic decomposition and $a_e=\mu_e(A)$, then

    $$a\,h_{\mu_A}(S)=\int_{\{e:a_e>0\}}h_{\mu_e}(T)\,d\eta(e).$$

    The section **sweeps** when $\bigcup_{n\ge1}T^{-n}A$ is conull. Its measure on a component is one if $a_e>0$ by the ergodic theorem, zero otherwise by invariance. Thus sweep gives $a\,h_{\mu_A}(S)=h_\mu(T)$, including infinite entropy. Without sweep the formula for the *whole* space can fail even for an automorphism: put equal masses on a fixed point and a bilateral fair-coin shift, and take just the point as $A$. Its return rate is zero while the ambient entropy is $(\ln 2)/2$.

## Why the component formula holds

Hochman's ergodic decomposition theorem (5.4.1) gives a countably generated invariant component label modulo null sets, with law $\eta$ and conditional probability kernel $e\mapsto\mu_e$. In its proof, conditional Birkhoff limits for a countable determining family are constant on almost every label fibre; this is what gives ergodicity, not the mere existence of a conditional kernel. Sampling under $\mu_A$ changes the label law to $(a_e/a)\,d\eta$. On $a_e>0$ its conditional law assigns $B\subseteq A$ the mass $\mu_e(B)/a_e$, measurable in $e$ for Borel $B$. These laws are supported on their label fibres and are ergodic for the same first positive return map by the ergodic case (set $S(x)=x$ on the Borel null set of nonreturners in $A$). They disintegrate $\mu_A$ by integration; an $S$-invariant event has conditional mass zero or one and so agrees modulo zero with a label event. Thus these are the induced components. No conditional probability on a zero-weight fibre is needed.

Here is the entropy integration step for either system. For a finite observation $P$ write $P^n$ for its length-$n$ name. Let $D_m$ be increasing finite partitions generating the component label. For each $m$, conditioning on the invariant label $D_m$ changes $H(P^n)$ by at most $H(D_m)$ for the **whole** block, and the conditioned block entropies are subadditive. Hence $h(T,P)=\inf_n H(P^n\mid D_m)/n$. Take the infimum over $m$ and interchange the two infima. For fixed $n$, conditional atom probabilities converge to the component probabilities, giving $\inf_m H(P^n\mid D_m)=\int H_{\mu_e}(P^n)\,d\eta$. Dividing by $n$ and passing to the limit uses subadditivity and domination by $\ln |P|$. This gives $h(T,P)=\int h_{\mu_e}(T,P)\,d\eta$. Finally take increasing finite partitions generating the Borel sets: their rates exhaust KS entropy for every component and for the total law. Monotone convergence gives the system identity in $[0,\infty]$ and the exhaustion also gives measurability of the component entropies. Integrating the ergodic return formula against the changed label law now gives the displayed formula without subtracting infinities.

## Depends on

- [Partition rate and system entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Recurrence on the observation set](../ae-frequently-mem-of-mem.md)

## Proof depends on

- [Conditional Birkhoff limits on the invariant σ-algebra](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)
- [Conditional laws on standard Borel spaces](../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Convergence of conditional atom probabilities under increasing information](../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md)
- [Time averages in an ergodic probability space](../birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Almost-sure and mean convergence of finite-name information](information-in-orbit-names.md)
- [Invariant mixtures](powers-products-and-mixtures.md)
- [Two-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §1.2, Theorem 1.2, pp. 33–34; E.17 and its solution, pp. 67–68, 74–76; E.38, p. 139 (the exercise omits the sweep condition).
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§5.3–5.4, Theorems 5.3.7 and 5.4.1, pp. 39–41 (disintegration on a standard Borel space); §10.5, Theorem 10.5.1 and Remark 10.5.4, pp. 89–91 (finite-alphabet block information, converted to nats).
- J. Buzzi, [*A minicourse on entropy theory on the interval*](https://arxiv.org/abs/math/0611337), 2006, §2, pp. 3–4 (exhaustion by finite partitions and integration of entropy over ergodic components).
- B. Forghani, [*Asymptotic entropy of transformed random walks*](https://arxiv.org/abs/1410.0457), 2014, Theorem 2.3, p. 6 (statement for an ergodic transformation, not the random-walk formula).
