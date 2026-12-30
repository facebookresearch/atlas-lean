# Uniform convergence implies ERM is an agnostic PAC learner

Let $Z$ be a measurable space of examples, $\ell$ a real-valued loss on hypotheses and examples, and $C$ a class of hypotheses with $\ell(h,z)\ge0$ for all $h\in C$ and $z\in Z$. Write $L_D$ for the expected risk under a distribution $D$. Suppose that $C$ has the [uniform convergence property](uniform-convergence-property-and-eps-representative-samples.md) with sample complexity $m^{UC}$. Let $\varepsilon,\delta\in(0,1)$, let $m\ge1$ be an integer with $m\ge m^{UC}(\varepsilon/2,\delta)$, and let $A$ be a map that assigns to every sample $S\in Z^m$ an [empirical risk minimizer](../empirical-risk-minimization/is-erm.md) $A(S)$ over $C$ on $S$. Then for every probability distribution $D$ on $Z$ the losses $\ell(h,\cdot)$, $h\in C$, and $\ell(A(S),\cdot)$, $S\in Z^m$, are integrable and almost everywhere nonnegative, and

$$
D^m\Bigl(\bigl\{S\in Z^m:\ L_D(A(S))>\inf_{h\in C}L_D(h)+\varepsilon\bigr\}\Bigr)\le\delta .
$$

If this set is not measurable, $D^m$ stands for its outer measure. So $A$ is an [agnostic PAC learner](../agnostic-pac-learning/is-agnostic-paclearner-for.md) for $C$ with accuracy $\varepsilon$ and confidence $\delta$.

That every sample has an empirical risk minimizer is an assumption. Without this assumption one uses [approximate minimizers](approximate-erm-under-uniform-convergence.md).

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Lemma 4.2 and Corollary 4.4. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
