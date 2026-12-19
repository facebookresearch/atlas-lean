# Limits of two-party differential privacy

McGregor, Mironov, Pitassi, Reingold, Talwar and Vadhan proved that two parties holding private bit strings cannot estimate their inner product accurately under information-theoretic differential privacy, although a trusted curator can.

**Theorem (McGregor–Mironov–Pitassi–Reingold–Talwar–Vadhan, 2010).** Fix $\varepsilon > 0$. Consider two-party randomized protocols in which Alice holds $x \in \{0,1\}^n$ and Bob holds $y \in \{0,1\}^n$, and call such a protocol $\varepsilon$-differentially private if, for every $y$, the distribution of Bob's view (his input, coins and the transcript) changes by a factor at most $e^{\varepsilon}$ on every event when one bit of $x$ is changed, and symmetrically for Alice's view with respect to $y$; no computational restriction is placed on either party. Then there are constants $c_\varepsilon, p_\varepsilon > 0$ depending only on $\varepsilon$ such that for every such protocol and every function $\hat f$ of either party's view, when $x$ and $y$ are independent and uniformly random, $\lvert \hat f - \langle x, y \rangle \rvert \ge c_\varepsilon \sqrt n / \log n$ with probability at least $p_\varepsilon$, for all sufficiently large $n$. By contrast, a trusted curator that receives both inputs can release $\langle x, y \rangle + Z$ with $Z$ Laplace of scale $1/\varepsilon$, which is $\varepsilon$-differentially private with respect to changing one bit of either input and has expected error $1/\varepsilon$.

## Expansion

Differential privacy of each view implies that, conditioned on any transcript, the inputs remain independent and each retains the structure of a Santha–Vazirani-like source: each bit stays unpredictable given the others up to a bias controlled by $\varepsilon$. The key lemma is a randomness-extraction property of the inner product: for two independent sources of this type, $\langle x, y \rangle$ has a component with standard deviation of order $\sqrt n$ that no function of the transcript and one party's input can predict, up to a logarithmic loss from conditioning. The lower bound follows. The curator comparison is the Laplace mechanism applied to a function of sensitivity one.

Key unstated prerequisites needed before this node is ready for formalization:

- Differential privacy of each party's view with respect to the other party's input, in the information-theoretic two-party model.
- Santha–Vazirani sources and the preservation of their structure under conditioning on a differentially private transcript.
- Anti-concentration of the inner product of independent unpredictable sources.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

- [Differential privacy](../differential-privacy/differentially-private.md)
- [The Laplace mechanism is differentially private](../laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)

## Sources

- A. McGregor, I. Mironov, T. Pitassi, O. Reingold, K. Talwar and S. Vadhan, "The Limits of Two-Party Differential Privacy", Proc. 51st IEEE FOCS (2010), 81–90, [https://doi.org/10.1109/focs.2010.14](https://doi.org/10.1109/focs.2010.14) (the main lower-bound theorem for inner product and Hamming distance in the information-theoretic setting).
