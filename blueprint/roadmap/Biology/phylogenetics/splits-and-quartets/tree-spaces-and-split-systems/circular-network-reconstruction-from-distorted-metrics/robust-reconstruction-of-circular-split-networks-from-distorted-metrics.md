# Robust reconstruction of circular split networks from distorted metrics

**Setting.** Let $X$ be a finite set of taxa with $|X|\ge2$. A *split* of $X$ is an unordered bipartition $\{S_1,S_2\}$ into non-empty parts. A weighted split network $N=(X,\mathcal{S},w)$ has distinct splits with weights $w(S)>0$, and any two distinct taxa are separated by some split: $\mathcal{S}|_{x,y}\neq\emptyset$ for $x\ne y$ (with $\mathcal{S}|_{x,y}$ as below); it is *circular* if for some ordering $x_1,\dots,x_n$ of $X$ every split separates a contiguous block $\{x_p,\dots,x_q\}$ from the rest. Two splits are *compatible* if one of the four part intersections is empty. For $x,y\in X$ let $\mathcal{S}|_{x,y}$ be the splits separating them, and for a set $\mathcal{A}$ of splits let $d(x,y;\mathcal{A})=\sum_{S\in\mathcal{S}|_{x,y}\cap\mathcal{A}}w(S)$; the network metric is $d=d(\cdot,\cdot;\mathcal{S})$. Define

- the *minimum weight* $\epsilon_N=\min_S w(S)$;
- the *chord depth* $\Delta_N=\max_S\min\{d(x,y;\mathcal{C}(S)):S\in\mathcal{S}|_{x,y}\}$, where $\mathcal{C}(S)$ is the set of splits compatible with $S$;
- the *maximum incompatibility* $\Omega_N=\max_S\sum_{S'\in\mathcal{I}(S)}w(S')$, where $\mathcal{I}(S)$ is the set of splits incompatible with $S$.

Let $\tau,R>0$. A dissimilarity, that is a symmetric map $\hat d:X\times X\to[0,+\infty]$ with $\hat d(x,x)=0$, is a $(\tau,R)$-*distorted metric* of $N$ if $\hat d(x,y)$ is finite and $|d(x,y)-\hat d(x,y)|<\tau$ whenever $d(x,y)<R+\tau$ or $\hat d(x,y)<R+\tau$: estimates are accurate only on short distances, as with distances estimated from finite DNA sequences.

**Model of computation.** A program has finitely many stacks of reals and acts on them by pushing rational constants, copying, popping, the four arithmetic operations (with $x/0=0$), comparison with $0$, jumps and halting; each instruction is one step, with exact real arithmetic.

**Theorem.** There is one program and one polynomial $p$ such that the following holds for every circular network $N$ on $n$ taxa, all upper bounds $\Delta\ge\Delta_N$ and $\Omega\ge\Omega_N$, and every $(\tau,R)$-distorted metric $\hat d$ of $N$ with

$$\tau<\tfrac14\epsilon_N\qquad\text{and}\qquad R>3\Delta+7\Omega+\tfrac52\epsilon_N.$$

Given only the number of taxa, $\tau$, $\Delta$, $\Omega$ and the matrix of $\hat d$ (and no splits or weights), the program halts within $p(n)$ steps and outputs exactly the splits of $\mathcal{S}$, each once, each with a weight estimate $\hat w(S)>0$ satisfying $|\hat w(S)-w(S)|<2\tau$.

## Remarks

The source states its result with the network's own parameters and without a model of computation (Theorem 1): "Suppose $N = (X, \mathcal{S}, w)$ is a circular network. Given a $(\tau, R)$-distorted metric with $\tau < \frac14 \epsilon_N$ and $R > 3\Delta_N + 7\Omega_N + \frac52 \epsilon_N$, the split set $\mathcal{S}$ can be reconstructed in polynomial time together with weight estimates $\hat w : \mathcal{S} \to (0, +\infty)$ satisfying $|\hat w(S) - w(S)| < 2\tau$." Taking $\Delta=\Delta_N$ and $\Omega=\Omega_N$ above gives that form.

The linear dependence on $\Omega_N$ is necessary (Example 1): there are pairs of distinct circular networks, with all split weights $1$, that cannot be distinguished from a distorted metric whose accuracy radius is sublinear in the maximum incompatibility.

The source's definition fixes the signs of the tolerance and the radius: "Suppose $\mathcal{N}=(\mathcal{X},\mathcal{S},w)$ is a split network with associated metric $d$. Let $\tau,R>0$. We say that a dissimilarity $\hat{d}:\mathcal{X}\times\mathcal{X}\to[0,+\infty]$ is a $(\tau,R)$-distorted metric of $\mathcal{N}$ if $\hat{d}$ is accurate on "short" distances" (Definition 6, Section 1.1). Its dissimilarities are symmetric with zero diagonal: "We refer to a function $d:\mathcal{X}\times\mathcal{X}\to[0,+\infty]$ as a dissimilarity over $\mathcal{X}$ if it is symmetric and $d(x,x)=0$ for all $x$." (Section 1.1, before Definition 4).

The separation of distinct taxa is a standing assumption of the source, stated after its definition of split networks: "For simplicity, we assume that $\mathcal{S}|_{x,y}\neq\emptyset$ for all $x,y\in\mathcal{X}$. (Taxa not separated by a split can be identified.)" (Section 1.1). It leaves the number of taxa implicit, writing $|\mathcal{X}|=n$ (Section 1.1, after Definition 3); the statement takes $|X|\ge2$, which the source presupposes.

The source's algorithm takes "a distorted metric of a circular network $\mathcal{N}$ together with bounds on $\Delta_{\mathcal{N}}$, $\Omega_{\mathcal{N}}$ and $\epsilon_{\mathcal{N}}$" (Section 2, "From small regions to full networks"), with "Input: $\mathcal{X}$, $\tau$, $\Delta$, $\Omega$ and a $(\tau,R)$-distorted metric $\hat{d}$ with $R>3\Delta+7\Omega+10\tau$" (Algorithm 2), and its analysis takes these to be the network's own parameters: "In the remainder of this section, $\mathcal{N}=(\mathcal{X},\mathcal{S},w)$ is a circular network with minimum weight $\epsilon$, chord depth $\Delta$ and maximum incompatibility $\Omega$." (Section 3). It counts "the running time of the algorithm" as $O(n^{8})$ (Section 3.2, "Proof of Theorem 1"), without naming a model of computation.

The source compares the radius condition with the tree case: "In [DMR11, Section 4], it was shown that in the tree case the accuracy radius must depend linearly on the depth. The following example shows that the accuracy radius must also depend linearly on the maximum incompatibility." (Section 1.2, "Statement of results", before Example 1).

## Expansion

Derived here, not stated in the source: for $x=y$ the set $\mathcal{S}|_{x,x}$ is empty, as no split separates a taxon from itself, so the source's assumption "for all $x,y\in\mathcal{X}$" is read for distinct taxa, as in the setting above. With $|X|\ge2$ and that separation, $\mathcal{S}$ is nonempty, so $\epsilon_N$, $\Delta_N$ and $\Omega_N$ are a minimum and maxima over nonempty finite sets.

The algorithm works locally. For every pair $x,y$ with $\hat d(x,y)\le\Delta+\Omega+\tau$, it takes the ball of taxa near the pair, where all distances are accurately estimated, and reconstructs the circular split system restricted to that ball by isolation indices: a split's isolation index $\alpha_d(S)$, the minimum over quartets across $S$ of a four-point-condition gap, recovers its weight on a circular split system. These *mini reconstructions* are then extended to bipartitions of all of $X$ by assigning each far taxon to the side indicated by short-distance comparisons. Correctness of the mini reconstructions, correctness of the extension, and exhaustivity (every split of $N$ has a witnessing pair within distance $\Delta+\Omega+\tau$, because $d(x,y)=d(x,y;\mathcal{C}(S))+d(x,y;\mathcal{I}(S))$) give $\hat{\mathcal{S}}=\mathcal{S}$, and the weight bound follows from the $\tau$-accuracy of the quartet sums. Unlike Neighbor-Net, which uses all distances, the method never relies on long, unreliable distance estimates.

## Sources

- Sebastien Roch, Kun-Chieh Wang, "Circular Networks from Distorted Metrics", in *Research in Computational Molecular Biology* (RECOMB 2018), Lecture Notes in Computer Science, vol. 10812, Springer (2018), 167–176, <https://doi.org/10.1007/978-3-319-89929-9_11>. A refereed conference version of the preprint cited next, with the same abstract. Locators and quotations are those of arXiv:1707.05722v1.
- Sebastien Roch, Kun-Chieh Wang, "Circular Networks from Distorted Metrics", arXiv:1707.05722v1 (2017): Section 1.1 (split networks, compatibility, circularity, isolation index, distorted metrics, Definition 6), Section 1.2 (minimum weight, chord depth, maximum incompatibility; main reconstruction theorem and the lower-bound example), Section 3 (propositions on mini reconstruction, bipartition extension, exhaustivity and weight estimates). <https://doi.org/10.48550/arXiv.1707.05722>
