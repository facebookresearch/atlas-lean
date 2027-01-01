# Vector addition systems with labelled actions

A *vector addition system* in Leroux's sense is a triple $\mathcal{V} = (\Sigma, n, \delta)$ of a nonempty finite alphabet $\Sigma$ of actions, a dimension $n \in \mathbb{N}$ and a displacement function $\delta : \Sigma \to \mathbb{Z}^n$, extended to words by $\delta(\epsilon) = 0$ and $\delta(a_1 \cdots a_k) = \delta(a_1) + \dots + \delta(a_k)$. A *configuration* is a vector of $\mathbb{N}^n$ and an *extended configuration* a vector of $\mathbb{N}_\top^n$, where $\mathbb{N}_\top = \mathbb{N} \cup \{\top\}$ with $k \le \top$ for every $k \in \mathbb{N}_\top$, and the limit of a nondecreasing sequence in $\mathbb{N}_\top$ is its least upper bound. On $\mathbb{N}_\top$, $x \preceq y$ means that $x = y$ or $y = \top$; the orders $\le$ and $\preceq$ are extended to vectors componentwise.

For an action $a$, extended configurations satisfy $x \xrightarrow{a} x'$ if $x' = x + \delta(a)$, where $\top + z = \top$ for every $z \in \mathbb{Z}$; as $x'$ is an extended configuration, the finite components of $x + \delta(a)$ are nonnegative. For a word $\sigma = a_1 \cdots a_k$ the relation $\xrightarrow{\sigma}$ is the composite of $\xrightarrow{a_1}, \dots, \xrightarrow{a_k}$, the relation $\xrightarrow{\epsilon}$ is the identity, and $x \xrightarrow{*} x'$ if $x \xrightarrow{\sigma} x'$ for some word $\sigma$; then $x$ and $x'$ have $\top$ in the same components. The *reachability problem* asks, given configurations $s$ and $s'$, whether $s \xrightarrow{*} s'$.

For extended configurations $m$ and $m'$, the *language* of $(m, \mathcal{V}, m')$ is

$$L(m, \mathcal{V}, m') = \{\sigma \in \Sigma^* \mid s \xrightarrow{\sigma} s' \text{ for some configurations } s \preceq m \text{ and } s' \preceq m'\},$$

and for sets $S$ and $S'$ of configurations

$$\mathrm{post}^*(S) = \{s' \in \mathbb{N}^n \mid s \xrightarrow{*} s' \text{ for some } s \in S\}, \qquad \mathrm{pre}^*(S') = \{s \in \mathbb{N}^n \mid s \xrightarrow{*} s' \text{ for some } s' \in S'\}.$$

The *Parikh image* of a word $\sigma$ is the function $\|\sigma\| : \Sigma \to \mathbb{N}$ giving the number of occurrences of each action in $\sigma$, and the Parikh image of a language is the set of the Parikh images of its words.

## Depends on

- [Vector addition systems](../../vector-addition-systems.md)
- [Parikh image of a language](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/parikh-image.md)

## Proof depends on

None.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 2: the notation, vector addition systems, configurations and extended configurations, the relations $\xrightarrow{\sigma}$ and $\xrightarrow{*}$, Definition 2.1, the language $L(m, \mathcal{V}, m')$ and the sets $\mathrm{post}^*$ and $\mathrm{pre}^*$, pp. 2–3.
