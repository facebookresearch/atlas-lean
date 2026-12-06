# Slutsky's theorem for a random matrix times a random vector

For each $L=1,2,\ldots$, let $A_L$ be a random $k\times m$ real matrix and $Y_L$ a random vector in $\mathbb R^m$ on the same probability space $(\Omega_L,P_L)$. The space may depend on $L$. Suppose $Y_L\Rightarrow Y$ and, for a deterministic matrix $A$ and every $\varepsilon>0$,

$$P_L(\|A_L-A\|>\varepsilon)\longrightarrow 0.$$

Then $A_LY_L\Rightarrow AY$ in $\mathbb R^k$. Here $\Rightarrow$ means weak convergence of laws; $Y$ may live on another probability space. No independence between $A_L$ and $Y_L$ is assumed.

## Proof

**First keep the pair together.** To see why varying sample spaces cause no problem, write $\nu_L$ for the joint law of $(A_L,Y_L)$. Each $\nu_L$ can be realized by a pair $(B_L,V_L)$ on the unit interval with Lebesgue probability $\lambda$: for each fixed $L$, apply the Skorokhod representation theorem to the *constant* sequence of laws $\nu_L,\nu_L,\ldots$ on $\mathbb R^{k\times m}\times\mathbb R^m$. This uses no convergence of the sequence $(\nu_L)_L$. Realizing the two marginals separately would not preserve their dependence.

Since $V_L$ has the law of $Y_L$, continuous mapping by $y\mapsto(A,y)$ gives $(A,V_L)\Rightarrow(A,Y)$. In the maximum metric on the product, the distance from $(B_L,V_L)$ to $(A,V_L)$ is exactly $\|B_L-A\|$. For every $\varepsilon>0$ the exceptional set where this exceeds $\varepsilon$ has measure $\lambda(\|B_L-A\|>\varepsilon)=P_L(\|A_L-A\|>\varepsilon)\to0$. The converging-together theorem on this one probability space gives $(B_L,V_L)\Rightarrow(A,Y)$, hence $(A_L,Y_L)\Rightarrow(A,Y)$ by equality of their joint laws.

**Then multiply.** The map $g:\mathbb R^{k\times m}\times\mathbb R^m\to\mathbb R^k$, $g(M,y)=My$, is bilinear. Its $i$th coordinate is the polynomial $\sum_{j=1}^m M_{ij}y_j$ in the $km+m$ input coordinates, so $g$ is jointly continuous. The product space is Polish, and $g$ is Borel measurable with no discontinuities. Continuous mapping of the joint laws therefore gives the claimed limit. For $k=m=1$ the map is ordinary multiplication; a rectangular matrix acts on a vector, not by scalar multiplication.

## Why marginal convergence is not enough

In dimension one, let $U$ be $0$ or $1$ with probability $1/2$ each. Set $Y_L=U$ for every $L$, and take $A_L=U$ for even $L$ and $A_L=1-U$ for odd $L$. Both marginal laws are $\mu=\operatorname{Bernoulli}(1/2)$ at every index, so their independent product measure $\mu\otimes\mu$ stays fixed. The laws of the arithmetic products $A_LY_L$, however, alternate: at even indices $A_LY_L=U$ has law $\mu$; at odd indices $A_LY_L=U(1-U)=0$ has law $\delta_0$. Since these subsequential limits differ, $A_LY_L$ cannot converge in distribution to $AY$ for any coupling $(A,Y)$ of the limiting marginals. This alternates the [two binary populations with identical margins](../../distributions/distribution-functions/joint-laws-with-given-margins/ecological-inference-counterexample.md).

## Depends on

- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Skorokhod representation on a Polish space](../skorokhod-representation-theorem/skorokhod-representation.md)
- [Converging together in a pseudo-emetric space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)
- [Continuity of polynomial coordinate maps](../../../AlgebraicGeometry/not-yet-classified/semialgebraic-triviality/polynomial-map-continuous.md)
- [Continuous mapping theorem on a Polish space](../continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)

## Expansion

Separate the reusable joint-convergence result from the matrix–vector corollary. The joint result must allow the probability space of the pair to vary with $L$ and require one limiting coordinate to be deterministic. The corollary applies the rectangular matrix action to that joint limit, not to two separate marginal limits.

## Related topics

- [Slutsky's theorem for a scalar multiple on one probability space](../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Chapter 2, Lemma 2.8. For the proposed split, compare the lemma and its surrounding sample-space convention with the joint-convergence step above. The common-space reduction here is derived from the linked results.
