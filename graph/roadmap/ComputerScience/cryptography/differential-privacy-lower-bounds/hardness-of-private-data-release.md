# Computational hardness of differentially private data release

Dwork, Naor, Reingold, Rothblum and Vadhan showed that traitor-tracing schemes yield efficiently computable counting queries that no efficient differentially private algorithm can answer accurately all at once.

**Theorem (Dwork–Naor–Reingold–Rothblum–Vadhan, 2009).** Let $\kappa$ be a security parameter and $n = n(\kappa) \le \mathrm{poly}(\kappa)$. Consider a traitor-tracing scheme $(\mathrm{Gen}, \mathrm{Enc}, \mathrm{Dec}, \mathrm{Trace})$ for $n + 1$ users that encrypts single bits with perfect correctness, with user keys of length $k(\kappa)$ and ciphertexts of length $c(\kappa)$, both polynomial. In the tracing game a probabilistic polynomial-time pirate, given the keys of a coalition $S \subseteq [n+1]$ with $|S| = n$, outputs a decoder circuit $P$ (stateless, mapping ciphertexts of length $c$ to bits); $P$ is good if for each $b \in \{0,1\}$ it outputs $b$ on a fresh encryption of $b$ with probability at least $0.9$; then $\mathrm{Trace}$, with the tracing key and oracle access to $P$ on arbitrary ciphertexts of length $c$, outputs a user or nothing. Assume: (completeness) for every such pirate and coalition, $\Pr[P \text{ is good and } \mathrm{Trace}^P \notin S] \le \mathrm{negl}(\kappa)$; and (soundness) for every such pirate and coalition, whether or not $P$ is good, $\Pr[\mathrm{Trace}^P \in [n+1] \setminus S] \le \mathrm{negl}(\kappa)$. For a ciphertext $\gamma$ let $q_\gamma$ be the counting query on databases $D \in (\{0,1\}^{k})^n$ given by $q_\gamma(D) = \frac{1}{n} \lvert\{ i : \mathrm{Dec}(D_i, \gamma) = 1 \}\rvert$. Then there is no polynomial-time algorithm $\mathcal{A}$, together with a polynomial-time evaluator $E$, such that $\mathcal{A}$ is $(\varepsilon, \delta)$-differentially private with respect to changing one row, for a constant $\varepsilon$ and $\delta = o(1/n)$, and on every database $D$ of $n$ keys, with probability at least $3/4$ over the coins of $\mathcal{A}$ the output $z = \mathcal{A}(D)$ satisfies $\lvert E(z, \gamma) - q_\gamma(D) \rvert \le 1/3$ simultaneously for all ciphertexts $\gamma \in \{0,1\}^{c}$. This is a statement about efficient sanitizers that answer all these queries through an evaluator; it is distinct from the hardness of producing synthetic databases.

## Expansion

Suppose such $\mathcal{A}$ and $E$ exist. For a database $D$, consider the pirate that runs $\mathcal{A}(D)$ to obtain $z$ and outputs the circuit $P_z(\gamma) = [E(z, \gamma) \ge 1/2]$; it is efficient and uses only the keys in $D$. If $z$ is accurate on every query ciphertext, then on a genuine encryption of $b$ all keys decrypt to $b$, so $q_\gamma(D) = b$ and $P_z$ outputs $b$ with probability $1$; thus $P_z$ is good whenever $z$ is accurate, an event of probability at least $3/4$.

Take $D$ to be the keys of users $1, \dots, n$ produced by $\mathrm{Gen}$, with coalition $S = [n]$. By completeness, $\Pr[\mathrm{Trace}^{P_z} \in [n]] \ge \Pr[P_z \text{ good}] - \mathrm{negl}(\kappa) \ge 3/4 - \mathrm{negl}(\kappa)$, the probability being over key generation, the coins of $\mathcal{A}$ and of $\mathrm{Trace}$. Hence some fixed $i \le n$ is accused with probability at least $(3/4 - \mathrm{negl}(\kappa))/n$. Now run the same procedure on the neighbouring database $D_{-i}$, in which row $i$ is replaced by the key of user $n+1$, so that the coalition is $[n+1] \setminus \{i\}$. Soundness applies to this pirate whatever the quality of its output, so $i$ is accused with probability at most $\mathrm{negl}(\kappa)$. The accusation of $i$ is a post-processing of the output of $\mathcal{A}$ (with the keys and the tracing key drawn independently of $\mathcal{A}$'s coins), so differential privacy gives $(3/4 - \mathrm{negl}(\kappa))/n \le e^{\varepsilon}\,\mathrm{negl}(\kappa) + \delta$, which contradicts $\delta = o(1/n)$ for large $\kappa$, since $n \le \mathrm{poly}(\kappa)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Traitor-tracing schemes with the two-part tracing game (completeness for good decoder circuits, soundness for all decoders) and tracing oracles on arbitrary ciphertexts.
- Counting queries defined by decryption, and simultaneous accuracy of a sanitizer's output via an evaluator.
- Post-processing and row-level differential privacy with $\delta = o(1/n)$.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../differential-privacy/differentially-private.md)
- [Private multiplicative weights answers exponentially many counting queries](../privacy-accounting-lower-bounds-and-private-learning/fingerprinting-lower-bounds-and-adaptive-data-analysis/private-multiplicative-weights.md)

## Sources

- C. Dwork, M. Naor, O. Reingold, G. N. Rothblum and S. Vadhan, "On the complexity of differentially private data release", Proc. 41st ACM STOC (2009), 381–390, [https://doi.org/10.1145/1536414.1536467](https://doi.org/10.1145/1536414.1536467) (the main theorem relating traitor tracing to hardness of efficient private sanitization, with the tracing security notion used there).
