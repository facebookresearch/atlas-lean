# VC dimension of sign-activation neural networks

For a fixed feedforward architecture with underlying graph $(V, E)$ and the sign activation function,
the class $\mathcal{H}_{V,E,\mathrm{sign}}$ of functions computed by the network with all choices of weights
has VC dimension $O(|E| \log |E|)$.

## Expansion

This node states a precise result. A good expansion adds a page for each of the following
prerequisites and links it under the dependency sections below:

- Proof prerequisite: Sauer-Shelah-Perles lemma.
- Proof prerequisite: growth-function bounds for products and compositions of vector-valued function classes.

- Prove that if $\mathcal{H}=\mathcal{H}^{(T)}\circ\cdots\circ\mathcal{H}^{(1)}$, where each $\mathcal{H}^{(t)}$ is a class of maps from $\mathbb{R}^{|V_{t-1}|}$ to $\{\pm1\}^{|V_t|}$ and the [growth function](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function.md) $\tau$ of such a class at $m$ is the largest number of restrictions of its members to an $m$-point set, then $\tau_{\mathcal{H}}(m)\le\prod_{t=1}^{T}\tau_{\mathcal{H}^{(t)}}(m)$ for every $m$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, §20.4, proof of Theorem 20.6, p. 275).
- Prove that if $\mathcal{H}^{(t)}=\mathcal{H}^{(t,1)}\times\cdots\times\mathcal{H}^{(t,k)}$ is a product of classes of maps into $\{\pm1\}$, then $\tau_{\mathcal{H}^{(t)}}(m)\le\prod_{i=1}^{k}\tau_{\mathcal{H}^{(t,i)}}(m)$ for every $m$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, §20.4, proof of Theorem 20.6, p. 275).
- Prove that the homogeneous halfspaces $x\mapsto[\langle w,x\rangle>0]$, $w\in\mathbb{R}^d$, on $\mathbb{R}^d$ have VC dimension $d$ ([VC dimension of halfspaces](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)).
- Prove that a class of VC dimension $d$ with $1\le d\le m$ has growth function at most $(em/d)^d$ at $m$ ([Exponential bound on the growth function](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-exp-pow.md)).
- Prove that if the $i$th neuron of layer $t$ has $d_{t,i}\ge1$ incoming edges, then for every $m>d_{t,i}+1$ the class of maps it can implement has growth function at most $(em/d_{t,i})^{d_{t,i}}\le(em)^{d_{t,i}}$ at $m$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, §20.4, proof of Theorem 20.6, p. 275, with §6.5.1, Lemma 6.10, p. 74).
- Prove that for every $m>\max_{t,i}d_{t,i}+1$, $\tau_{\mathcal{H}_{V,E,\mathrm{sign}}}(m)\le(em)^{\sum_{t,i}d_{t,i}}=(em)^{|E|}$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, §20.4, proof of Theorem 20.6, p. 275, with §6.5.1, Lemma 6.10, p. 74).
- Prove that if a set of $m>\max_{t,i}d_{t,i}+1$ points is shattered by $\mathcal{H}_{V,E,\mathrm{sign}}$, then $2^m\le(em)^{|E|}$ and hence $m\le|E|\log(em)/\log 2$ (stated without proof in Shalev-Shwartz and Ben-David, 2014, §20.4, proof of Theorem 20.6, p. 275, with §6.5.1, Lemma 6.10, p. 74).
- Prove that for $a\ge1$ and $b>0$, every $x\ge4a\log(2a)+2b$ satisfies $x\ge a\log x+b$ (Shalev-Shwartz and Ben-David, 2014, Appendix A, Lemma A.2, p. 419).

## Depends on

None.

## Proof depends on

- [Feedforward network](backpropagation/net.md)
- [Growth function](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function.md)
- [Exponential bound on the growth function](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-exp-pow.md)
- [VC dimension of halfspaces](../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 20.6. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Author copy of Shalev-Shwartz and Ben-David (2014), `understanding-machine-learning-theory-algorithms.pdf`, SHA-256 5ad0c69c922e47e423f6b469e8cfbaf07beae6933185af746b670911a8d163f2, read; the step locators follow its printed pages.
