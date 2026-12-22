# Cryptography

Cryptographic schemes and their correctness and security reductions: the game-based framework of security proofs, the one-time pad and pseudorandom functions with the message authentication and encryption schemes built from them, hash functions (the birthday bound and the Merkle–Damgård construction), public-key encryption and key agreement, one-time signatures, identification protocols and zero-knowledge proofs; and differential privacy, the definition of privacy for statistical data analysis, with its composition theorems and the Laplace and exponential mechanisms.

[Mathematical Cryptanalysis: a semester course](#mathematical-cryptanalysis) starts with these questions: What did the observer see? Under which alternative and which baseline? With what advantage, resources, and assumptions?

- [Security games and proof techniques](security-games/README.md)
- [Post-quantum cryptography](post-quantum-cryptography/README.md)
- [Symmetric-key cryptography](symmetric-key/README.md)
- [Hash functions](hash-functions/README.md)
- [Public-key cryptography](public-key/README.md)
- [Signatures, identification and zero knowledge](signatures-and-protocols/README.md)
- [Differential privacy](differential-privacy/README.md)
- [Approximate differential privacy](approximate-differential-privacy/README.md)
- [Approximate max-divergence decomposition on finite spaces](approximate-max-divergence-decomposition-on-fini/README.md)
- [Differential privacy composition](differential-privacy-composition/README.md)
- [Differential privacy from density bounds](differential-privacy-from-density-bounds/README.md)
- [Discrete privacy mechanisms](discrete-privacy-mechanisms/README.md)
- [Hypothesis-testing characterization of differential privacy](hypothesis-testing-characterization-of-different/README.md)
- [k-fold adaptive composition and group privacy](k-fold-adaptive-composition-and-group-privacy/README.md)
- [Lower Bounds and Reconstruction Attacks for Differential Privacy](differential-privacy-lower-bounds/README.md)
- [Measure differential privacy](measure-differential-privacy/README.md)
- [Privacy-loss random variable and KL bound](privacy-loss-random-variable-and-kl-bound/README.md)
- [Renyi differential privacy](renyi-differential-privacy/README.md)
- [Laplace and exponential mechanisms](laplace-and-exponential-mechanisms/README.md)
- [Matrix mechanisms](matrix-mechanisms/README.md)
- [Unclonable Quantum Cryptography](unclonable-quantum-cryptography/README.md)
- [Cryptographic private machine learning](privacy-preserving-machine-learning/README.md)
- [Privacy Accounting, Lower Bounds and Private Learning](privacy-accounting-lower-bounds-and-private-learning/README.md)

## Related topics

- [Pseudorandomness and one-way functions](../../TheoryOfComputation/pseudorandomness-and-one-way-functions/README.md):
  the complexity-theoretic foundations: one-way functions, hard-core predicates (Goldreich–Levin)
  and hardness amplification (Yao's XOR lemma).
- [Natural proofs barrier](../../TheoryOfComputation/computational-complexity/hierarchy-theorems-and-barriers/natural-proofs-barrier/README.md):
  Razborov and Rudich's link from cryptography back to circuit lower bounds: pseudorandom function
  families in P/poly rule out natural proofs of lower bounds against P/poly.
- [Graph isomorphism and Arthur–Merlin proofs](../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/graph-isomorphism-and-arthur-merlin-proofs/README.md):
  the complexity of the problem behind the graph-isomorphism zero-knowledge proof.

- [Entropy and randomness extraction](randomness-extraction/README.md)
- [Program obfuscation](program-obfuscation/README.md)

## Mathematical Cryptanalysis

You query a box at three distinct inputs and observe three outputs drawn from a set of eight possible values. Two outputs match. Is that impossible, unsurprising, or evidence about a secret? The answer depends on whether the device samples a permutation, a function, or something else. This 14-week course develops the habit of specifying the experiment before interpreting the observation.

**Entry requirements:** discrete probability (including conditioning and independence), linear algebra over $\mathbb F_2$, and elementary group theory. No prior cryptanalysis is assumed. All examples are finite mathematical models. [KU Leuven's *Advanced Methods in Cryptography*](https://onderwijsaanbod.kuleuven.be/syllabi/e/H03G5AE.htm) motivates the choice of security models and analytical methods; the course here does not cover implementation attacks. Use the [separate post-quantum course](post-quantum-cryptography/README.md) for quantum models and constructions.

| Weeks | Start from | By the end, hand in |
|---|---|---|
| 1–3: evidence | Conditional probability → experiments and advantages → sampling with and without replacement | Two descriptions of the same collision: an exact event probability and an upper bound on a test's advantage. |
| 4–6: a local component | Binary vector spaces → differences → characters and masks | A difference row and a Walsh column, with their sampling laws, normalization, and a bijective counterexample. |
| 7–9: composition | Round permutations → XOR of error bits → sums over intermediate masks | A proof of piling-up, a joint distribution that defeats it, and a calculation separating a trail from a hull. |
| 10–11: lower bounds | Cyclic groups → hidden encodings → counting accidental equalities | A comparison of generic and explicitly represented groups, with the operations counted in each. |
| 12–14: synthesis | Quotient-field arithmetic → predict the fibers → enumerate independently | A short claim audit of the cube map, followed by a defense of what changes over four elements and what remains open. |

Use this format for every hand-in: **observable and decision rule; alternative and null distributions; advantage or success probability; time, data and oracle budget; indispensable hypotheses; one conclusion not licensed.**

### Unit 1. What counts as evidence?

An experiment specifies how the challenger samples hidden values, what the observer receives or may query, and which event counts as success. A null is a *distribution* of observations, not a synonym for “secure.” For a fixed bit-valued test $D$, with transcript $T$ including the available replies, use the [acceptance-gap convention](security-games/games-and-advantages/advantage.md):

$$
\Delta(D)=\big|\Pr_1[D(T)=1]-\Pr_0[D(T)=1]\big|.
$$

The probabilities include challenger and observer randomness. With equally likely worlds and the better orientation of the answer bit, guessing the world succeeds with probability $(1+\Delta)/2$, not $\Delta$. Record time (in which operations?), data (how many samples, from what law?), and queries (how many calls, to which interface, adaptive or fixed?). Three passive samples and three chosen forward queries need not have the same law.

**Four success events.** A two-world test is scored by its acceptance gap; its [guessing advantage](security-games/games-and-advantages/guess-advantage-bit-game.md) under equal priors is half that gap. To predict a hidden message $M$ (or a specified $h(M)$) from a transcript $T$, score the event $A(T)=h(M)$. Without observations the best success is $\max_y\Pr[h(M)=y]$; with observations use the [average conditional guessing probability](randomness-extraction/conditional-guessing-probability-and-min-entropy.md). To recover a key, score [equality with the sampled key](security-games/games-and-advantages/distinguishing-prediction-and-key-recovery/key-recovery-game.md) against the [blind-guess baseline](security-games/games-and-advantages/distinguishing-prediction-and-key-recovery/key-recovery-key-guessing.md). To forge, score a [valid message/tag pair for an unqueried message](symmetric-key/pseudorandom-functions/mac-game.md). The [identity-cipher separation](security-games/games-and-advantages/distinguishing-prediction-and-key-recovery/identity-cipher-key-recovery.md) compares the first and third experiments. A [query bound](security-games/oracle-algorithms/is-query-bounded.md) holds on every path; a sample budget counts independent observations instead, as in the parity-sign exercise of Unit 2.

**Worked exercise: answer the opening question.** Let $X$ have $N\ge1$ elements and take $q$ independent uniform draws *with replacement*. Conditional on $i$ different values so far, exactly $N-i$ choices avoid a repeat. Multiplying these **conditional**, not independent, probabilities gives, for $0\le q\le N$,

$$
P_{\rm coll}(N,q)=1-\prod_{i=0}^{q-1}(1-i/N).
$$

The empty product is one; $q=0,1$ give zero, and $q>N$ gives one by pigeonhole. Each pair ties with probability $1/N$; a union bound gives $P_{\rm coll}\le\min(1,\binom q2/N)$. For $N=8,q=3$, the exact answer is $1-(7/8)(6/8)=11/32$, not $3/8$. The latter counts pairs in expectation; an all-equal triple contributes three pairs but only one collision event. See [exact collision probability](hash-functions/birthday-bound/collision-prob-eq.md) and [birthday upper bound](hash-functions/birthday-bound/collision-prob-le.md).

Now the null is a uniformly random *permutation* of $X$ and the alternative a uniformly random *function* $X\to X$, sampled once. On three **distinct** forward queries, repeat-output detection has acceptance probabilities $0$ and $11/32$: a repeat excludes the permutation null in this ideal experiment. It is not evidence *against* a random function merely because the values repeat. The data are three replies; this fixed test needs three queries and at most three pair comparisons.

For **every** adaptive forward test using at most $q$ queries on every execution, couple the two oracles by assigning the same fresh label until the function would repeat a previous output on a new input; a repeated input receives its stored answer in both worlds. Thus $\Delta(D)\le P_{\rm coll}(N,q)\le\binom q2/N$. The [switching lemma](symmetric-key/pseudorandom-permutations/abs-prf-rand-sub-prp-rand-le.md) bounds a difference of acceptance probabilities, not the probability of any particular transcript. A constant test has gap zero even when the birthday probability is positive. [Boneh–Shoup, v0.6, Appendix B.1 and Theorem 4.4](https://toc.cryptobook.us/book.pdf) give the birthday analysis and the resulting comparison of block-cipher and PRF advantages.

**Counterexample: detection is not recovery.** Give the observer a flag that is always one in world 1 and fair in world 0, independent of a hidden fair message bit and an independent uniform $k$-bit key in both worlds. Reading one flag gives gap $1/2$, while the best message prediction succeeds with probability $1/2$ and exact key recovery with $2^{-k}$. A forgery is yet another event: output a valid message/tag pair for a fresh message after the allowed authentication queries. The flag experiment has no verification rule at all.

### Unit 2. What can a local component reveal?

Let an S-box be any map $S:\mathbb F_2^n\to\mathbb F_2^m$ with $n,m\ge1$. All vector sums below are XOR; $u\cdot x$ is the binary dot product. The [finite difference](symmetric-key/neural-differential-cryptanalysis/differential-transition-probability.md) asks: if I change the input by $a$, how often does the output change by $b$?

$$
D_aS(x)=S(x+a)+S(x),\qquad d_S(a,b)=\#\{x:D_aS(x)=b\}.
$$

Divide the count by $2^n$ for a **uniform input**. Every row sums to $2^n$; the zero row puts all its mass at zero. For $a\ne0$, the two distinct inputs $x,x+a$ always occur together, so entries are even. Differential uniformity is $\max_{a\ne0,b}d_S(a,b)$; attaining two is called *almost perfect nonlinear* (APN). For comparison, at two distinct inputs to a uniform random function the output difference is uniform. For a uniform permutation on $n$ bits it is uniform over the **nonzero** differences. These are averages over random maps, not prescriptions for every row of one fixed box.

**Specification route.** Start with [differential uniformity](symmetric-key/block-cipher-constructions/differential-uniformity.md). The [row scan](symmetric-key/block-cipher-constructions/difference-row-scan.md) specifies how to compute one complete histogram, including its zero bins. The [normalized transition](symmetric-key/neural-differential-cryptanalysis/differential-transition-probability.md) divides each count by the number of inputs.

A mask asks a different question: how often does input parity $u\cdot x$ agree with output parity $v\cdot S(x)$? For fixed $v\ne0$, the unnormalized Walsh coefficient, signed correlation and signed bias are

$$
W_S(u,v)=\sum_x(-1)^{u\cdot x+v\cdot S(x)},\qquad C_S(u,v)=2^{-n}W_S(u,v),\qquad \epsilon=\Pr[\text{agree}]-1/2=C_S(u,v)/2.
$$

Agreement thus has probability $(1+C_S)/2$. Orthogonality gives a useful independent check: $\sum_u(-1)^{u\cdot(x+y)}$ is $2^n$ if $x=y$ and zero otherwise (pair masks differing in a coordinate where $x+y$ is one). Expand the square of the Walsh sum and sum over $u$: only the $2^n$ diagonal pairs $x=y$ remain, each with character sum $2^n$. Thus $\sum_u W_S(u,v)^2=2^{2n}$, or $\sum_u C_S(u,v)^2=1$. This holds for *every* component; merely satisfying Parseval is not evidence of pseudorandomness. Read [Carlet, §§2.3, 3.4 and 11.3](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), in particular (2.48) for the unnormalized transform.

**How much data buys evidence?** Suppose the observed parity signs are independent across trials, with mean zero under the null and known mean $c>0$ under the alternative. Accept the alternative if the sample mean exceeds $c/2$. For $d$ trials its variance is at most $1/d$, so Chebyshev bounds each error probability by $4/(dc^2)$. With $d\ge32/c^2$ the acceptance gap is at least $3/4$. This costs $d$ observed input/output pairs and one parity comparison per pair. The calculation would not justify counting correlated or reused pairs as fresh trials.

For a complete lookup table, the [signed mask-correlation matrix](symmetric-key/block-cipher-constructions/signed-mask-correlation-matrix.md) is the object to measure. The [butterfly algorithm](symmetric-key/block-cipher-constructions/component-walsh-butterflies.md) computes one column: its [correctness statement](symmetric-key/block-cipher-constructions/component-walsh-butterflies-correct.md) specifies the value at each index, and its [cost statement](symmetric-key/block-cipher-constructions/component-walsh-butterflies-cost.md) counts additions and subtractions. Apply [Parseval on the Boolean cube](../../Combinatorics/boolean-functions/influence-sensitivity-and-noise-stability/kahn-kalai-linial-inequality/walsh-fourier-analysis-on-the-uniform-cube-and-t/khc-parseval.md) to the component sign as a separate check.

**Worked exercise: a bad inference from a good permutation.** Take the identity on $n$ bits. Every nonzero row is concentrated at $b=a$, with count $2^n$. For $v\ne0$, the Walsh coefficient at $u=v$ is $2^n$, all others zero. The output is uniform on a uniform input, yet *both* the difference and the matching parity are predicted perfectly. Balanced output alone tested the wrong observable.

### Unit 3. What survives composition?

A [Feistel round](symmetric-key/feistel-rounds/feistel-round.md) sends $(L,R)$ to $(R,L+f(R))$ on binary halves. Given $(U,V)$, recover $(V+f(U),U)$ even when $f$ is constant. An [SPN round](symmetric-key/piling-up-lemma-and-toy-substitution-permutation/spn-round.md) adds a key by XOR, applies the substitution, then permutes coordinates. Each step is invertible if the substitution is. Neither inverse proves pseudorandomness: two identical zero-function Feistel rounds compose to the identity. On a block space of size $M>1$, testing whether one fixed input is returned unchanged accepts this composition with probability one and a uniform permutation with probability $1/M$.

**Worked exercise: when may biases multiply?** Let $E_i$ be bits with $\Pr[E_i=0]=1/2+\epsilon_i$. The sign $(-1)^{E_i}$ has mean $2\epsilon_i$, and the sign of an XOR is always the product of the signs. **Mutual independence** permits taking expectations factor by factor. For $r\ge1$ this gives

$$
\Pr[E_1+\cdots+E_r=0]=\tfrac12\bigl(1+\prod_i 2\epsilon_i\bigr)=\tfrac12+2^{r-1}\prod_i\epsilon_i.
$$

Independent bits with zero-probabilities $3/4$ and $1/4$ agree with probability $3/8$. Now let $E_1=E_2=B$ for *the same* fair bit. Each bias is zero; their XOR is zero with probability one. What changed was the joint law, not the marginals. In Atlas the [piling-up lemma](symmetric-key/piling-up-lemma-and-toy-substitution-permutation/piling-up.md) uses a product law, and the [counterexample](symmetric-key/piling-up-lemma-and-toy-substitution-permutation/dep-joint-xor-correlation.md) uses the diagonal law.

Adjacent [SPN trail errors telescope](symmetric-key/piling-up-lemma-and-toy-substitution-permutation/trail-telescope.md): every interior parity occurs twice in the XOR, leaving the two boundary parities. This is a pointwise identity. The [trail bias formula](symmetric-key/piling-up-lemma-and-toy-substitution-permutation/trail-bias-matsui.md) additionally assumes a product *joint law of the error bits*. Picking masks, or knowing key bits are independent, does not by itself supply that law.

For fixed round maps $S,T$ (including any fixed key additions), the exact endpoint correlation instead satisfies

$$
C_{T\circ S}(u,w)=\sum_v C_S(u,v)C_T(v,w).
$$

Here $v$ ranges over all masks on the intermediate space. Expand the output sign $(-1)^{w\cdot T(y)}$ in the character basis of $y$, substitute $y=S(x)$ and average against $(-1)^{u\cdot x}$. Each signed summand is **one trail contribution**; their sum, the *linear hull*, can reinforce or cancel. See [Daemen, Govaerts and Vandewalle, *Correlation Matrices*, (15)–(16)](https://doi.org/10.1007/3-540-60590-8_21). This identity requires no independence. Translating a round's input by a fixed XOR key $k$ multiplies its coefficient at input mask $u$ by $(-1)^{u\cdot k}$ (substitute $x+k$ for $x$). Thus trail signs, and whether they cancel, can depend on the fixed key. For a **differential** trail the chain rule multiplies probabilities *conditional on the earlier differences*; using marginal table entries in their place needs a separate argument.

The formal targets are [Composition of signed mask-correlation matrices](symmetric-key/block-cipher-constructions/correlation-matrix-composition.md) for two maps of possibly different widths and [Linear hull for fixed binary rounds](symmetric-key/block-cipher-constructions/fixed-round-linear-hull.md) for a succession of fixed round permutations. Both differ from the product-joint piling-up statement above.

**Worked exercise: four trails, one identity.** On the eight three-bit words, let $S$ exchange 0 and 1 and fix the other six. Take $T=S$, and use the low-bit mask $u=w=1$. Since $S=S^{-1}$, changing variables gives $C_S(1,v)=C_S(v,1)$. Start with the low-bit sign of the identity and flip it at 0 and 1. Its correlation with mask 1 becomes $1/2$, with masks 3, 5 and 7 it becomes $-1/2$, and with even masks it remains zero. Each of the four nonzero trails contributes $1/4$; the endpoint correlation is one, as $S^2$ is the identity. The single-trail answer would be wrong by a factor of four.

### Unit 4. What does a lower bound rule out?

The switching inequality is information-theoretic: even unlimited local computation does not improve it within the stated query budget. A [computational hardness assumption](public-key/hardness-assumptions/README.md) instead posits that members of a specified efficient class cannot achieve a specified success on a specified input distribution. A black-box lower bound is a theorem, but only for the algorithms its interface permits.

Take a cyclic group of known prime order $p$, written additively with generator $g$. A uniformly random injection $\sigma$ assigns distinct $\ell$-bit labels to its elements, where $2^\ell\ge p$ and $\ell=O(\log p)$ across the family. Independently draw $x$ uniformly modulo $p$ and the classical algorithm's coins. The inputs are $\sigma(g),\sigma(xg)$; the output sought is $x$, whose blind-guess baseline is $1/p$. The algorithm can compute on visible strings, retain and compare them. It cannot inspect $\sigma$ or supply an arbitrary internal group element. An oracle call obtains the identity label, inverts an obtained element, or composes two obtained elements. Each call counts once; local bit operations are not the resource bounded here.

[MIT 18.783, Spring 2013, Lecture 11 §11.1, Theorem 11.1](https://math.mit.edu/classes/18.783/2013/LectureNotes11.pdf) gives this prime-order specialization of Shoup's bound: for at most $q$ calls and an integer $m\ge q+4\lceil\log_2 p\rceil$,

$$
\Pr_{x,\sigma,\mathrm{coins}}[A(\sigma(g),\sigma(xg))=x]\lt m^2/(2p).
$$

Why a square? In a symbolic execution each label stands for an affine form $a+bX$ modulo $p$. Distinct forms agree at at most one possible secret; until an accidental equality the random labels give no information about which such equality will occur. There are only quadratically many pairs. The lecture's additive allowance covers computing the identity and checking the proposed answer. For success at least $1/2$, set $m=q+4\lceil\log_2 p\rceil$; then $m>\sqrt p$, so $q=\Omega(\sqrt p)$ asymptotically. A bound larger than one at small $p$ or large $q$ is uninformative, not a predicted success rate.

**Which lower bound?** [Shoup’s probability bound](public-key/hardness-assumptions/shoup-s-generic-lower-bound-for-discrete.md) uses the [random-identifier experiment](security-games/generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/experiment.md); a strategy whose output ignores the secret [succeeds with probability exactly $1/p$](security-games/generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/win-prob-of-secret-independent.md). For the three-operation oracle, compare [Corollary 11.2 for deterministic algorithms](security-games/generic-group-lower-bounds/deterministic-generic-dlog-operation-count.md) with [Corollary 11.3 for Monte Carlo algorithms that use no random group elements](security-games/generic-group-lower-bounds/monte-carlo-generic-dlog-operation-count.md). Neither quantifies over unrestricted algorithms on an explicit representation.

**Counterexample to an unrestricted reading.** In the concrete additive group $\mathbb Z/p\mathbb Z$ with generator 1, expose the canonical residue representing the target. Its digits already encode $x$. Reading those digits is not an algorithm for the random-injection experiment. Conversely, finding an easy representation does not solve the problem in every representation. The [baby-step giant-step topic](security-games/baby-step-giant-step-discrete-logarithm-in-the-g/README.md) gives a generic upper-bound comparison; the [factoring game](public-key/hardness-assumptions/factor-game.md) samples RSA moduli and is a different problem.

### Worked capstone. Predict the cube map before listing it

Work in $K=\mathbb F_2[t]/(t^3+t+1)$ and set $F(x)=x^3$. The cubic takes value one at both binary inputs, so it has no root and is irreducible. Write $c_0+c_1t+c_2t^2$ as the integer $c_0+2c_1+4c_2$ **only for indexing**; addition is XOR, and multiplication is polynomial multiplication modulo the cubic. Read [Carlet, §§14.1–14.4](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf) for the field and power-map conventions.

The two general targets used below are [Monomial permutation polynomials of a finite field](../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial-x-pow-iff-copr.md) (exponent $3$, field sizes $8$ and $4$) and [Fibers of the cube difference in characteristic two](symmetric-key/block-cipher-constructions/cube-difference-fibers.md) (in any binary basis). The displayed tables are reproducible checks at those sizes, not separate general theorems.

1. **Permutation.** The nonzero group has order seven. Cubing fixes zero and has inverse $y\mapsto y^5$ on nonzero elements, since $3\cdot5=15\equiv1\pmod 7$. Thus all eight images are distinct without inspecting a table.
2. **Predict the rows.** For $a\ne0$, characteristic two gives $D_aF(x)=a^3+ax^2+a^2x$. Its linear part $L_a(x)=ax^2+a^2x$ is binary-linear since squaring is additive. The factorization $L_a(x)=ax(x+a)$ gives exactly the kernel $\{0,a\}$. Each nonempty fiber of $D_aF$ is a coset of this kernel; adding $a^3$ only translates the image. Eight inputs therefore hit four outputs twice each and miss four, for **every** nonzero $a$. In particular $\delta(F)=2$, and zero is never hit for $a\ne0$ because $F$ is injective.
3. **Check by direct arithmetic, without using the kernel argument.** Reducing cube products in index order gives $F(x)=(0,1,3,4,5,6,7,2)$. For example $F(t)=t^3=t+1$, index 3. For each $a$, tally $F(x)\mathbin{\oplus}F(x\mathbin{\oplus}a)$ over all eight indices. Below are the output indices with count 2; every unlisted count is zero. The excluded row $a=0$ has count 8 at zero alone.

    | Input difference $a$ | Output indices with count 2 |
    |---|---|
    | 1 | 1, 3, 5, 7 |
    | 2 | 2, 3, 4, 5 |
    | 3 | 1, 2, 4, 7 |
    | 4 | 4, 5, 6, 7 |
    | 5 | 1, 3, 4, 6 |
    | 6 | 2, 3, 6, 7 |
    | 7 | 1, 2, 5, 6 |

4. **Check a component without the difference table.** Take $v=1$, the constant-coefficient output bit (not an unspecified trace). Its truth table is $(0,1,1,0,1,0,1,0)$. In mask order $u=0,\dots,7$, count agreements with $u\cdot x$ and subtract disagreements: the spectrum is $(0,-4,0,4,0,4,0,4)$. For instance the low input bit agrees with this output bit twice, giving $2-6=-4$, correlation $-1/2$, bias $-1/4$. The sum of squares is $4\cdot4^2=64$. This is a sign- and scale-sensitive check of one column, not a measurement of a key.
5. **Change one hypothesis.** Use $\mathbb F_4=\mathbb F_2[t]/(t^2+t+1)$. The nonzero group now has order three: every nonzero cube is 1. The map is **not** a permutation. The same factorization still gives kernel $\{0,a\}$, so each nonzero row hits two outputs twice and misses two: APN survives, as does Parseval (sum of squares $16$). For example the images are $(0,1,1,1)$ and each nonzero row is $(2,2,0,0)$. Thus even a minimum possible differential uniformity does not imply bijectivity.

**Verdict.** Exhaustive enumeration establishes exact local statistics for these two *unkeyed* maps, not a sample estimate. It measures neither a keyed construction's distinguishing advantage nor its cost of key recovery. There is no key distribution, round construction, oracle game or adversarial budget for such a conclusion: the calculations neither prove nor refute the security of a keyed cipher.

### Which kind of evidence is this?

| Status | Example and scope |
|---|---|
| Proved in Lean (Atlas) | [Exact birthday count](hash-functions/birthday-bound/collision-prob-eq.md), [forward switching bound](symmetric-key/pseudorandom-permutations/abs-prf-rand-sub-prp-rand-le-birthday.md), [product-law XOR correlation](symmetric-key/piling-up-lemma-and-toy-substitution-permutation/correlation-xor.md). For discrete logs, [the squared bound](security-games/generic-group-lower-bounds/generic-dlog-win-prob-le-sq.md) concerns a deterministic equality-only tree given three labels: at most $(q+3)^2/p$ after $q$ operations. It is not the two-input arbitrary-bit-string theorem above. |
| Proved in Lean (pinned Mathlib ingredients) | [`AddChar.wInner_cWeight_eq_boole`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean#L58-L64) is character orthogonality for the normalized inner product; [`FiniteField.pow_card_sub_one_eq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L218-L224) gives the power identity for a nonzero field element. Neither citation is a machine proof of the displayed cube tables. |
| Stated in Atlas | The [difference-table roadmap statement](symmetric-key/neural-differential-cryptanalysis/differential-transition-probability.md) defines counts and probabilities. The [random-identifier Shoup statement](public-key/hardness-assumptions/shoup-s-generic-lower-bound-for-discrete.md) is a published mathematical theorem; its [finite probability bound in Atlas](https://github.com/facebookresearch/atlas-lean/blob/1e386c677583872c07bcc1bd4737e3c67f9c0976/WantedExt/ComputerScience/RandomEncodingGenericGroupBound.lean#L32-L46) is `theorem_wanted`, not a proof. |
| Genuinely open | The two existence questions below concern mathematics and computation, not the absence of a repository declaration. |

### Two research questions, checked December 4, 2026

1. **Does any even dimension $n\ge8$ admit an APN permutation of $\mathbb F_2^n$?** Open. One example in one such dimension would settle existence, not classify the permutations or settle every even dimension. The known six-dimensional example is outside the quantifier; the cube over four elements is not even a permutation. [Carlet, §§11.3 and 13.6](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf) and [Bellini, November 2026, abstract and §1](https://arxiv.org/abs/2611.10269v1) distinguish these claims. Bellini rules out permutation representatives in the 25 classes of quadratic APN functions studied in dimension ten and their switching closure, not in all dimension-ten classes. Failure to find an example in a finite search proves nonexistence only for a search space shown to be exhausted; even exhausting one dimension would not settle all larger even ones.
2. **Can a classical randomized algorithm factor every integer with bounded error in time polynomial in its bit length?** Open. For every binary $N\ge2$, one algorithm must return the entire prime factorization with probability at least $2/3$ over its coins within $\mathrm{poly}(\lfloor\log_2 N\rfloor+1)$ bit operations. This is a search problem, not primality testing or success on one distribution of moduli. A [November 2026 factoring manuscript](https://github.com/google-research/google-research/tree/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/integer_factorization) reports a classical Las Vegas algorithm with a subexponential expected-time bound. Its displayed $L_N[1/3,105]$ scale grows faster than every fixed power of $\log N$: that upper bound neither supplies a polynomial guarantee nor proves one impossible. Shor's polynomial-time theorem uses a quantum model; Shoup's generic lower bound concerns discrete logarithms, not arbitrary classical factoring algorithms.
