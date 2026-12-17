# Minimum description length bound

Let $\mathcal{H}$ be a countable hypothesis class with a prefix-free description language
$d : \mathcal{H} \to \{0,1\}^*$, write $|h|$ for the length of $d(h)$, and let the loss take values in
$[0,1]$. For every $m$ and $\delta \in (0,1)$, with probability at least $1-\delta$ over $S \sim
\mathcal{D}^m$, for all $h \in \mathcal{H}$,

$$L_\mathcal{D}(h) \le L_S(h) + \sqrt{\frac{|h| + \ln(2/\delta)}{2m}}.$$


## Expansion

This node states a precise result. A good expansion adds a page for each of the following
prerequisites and links it under the dependency sections below:

- Proof prerequisite: Finite classes: agnostic uniform convergence and PAC bound.

- Prove that every prefix-free set $S\subseteq\{0,1\}^*$ of strings satisfies $\sum_{\sigma\in S}2^{-|\sigma|}\le1$ (Shalev-Shwartz and Ben-David, 2014, §7.3, Lemma 7.6, p. 90).
- Prove that if $w:\mathbb N\to(0,1]$ satisfies $\sum_{n}w(n)\le1$ and $\mathcal{H}=\bigcup_{n\in\mathbb N}\mathcal{H}_n$, where each $\mathcal{H}_n$ has the [uniform convergence property](agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md) and $\epsilon_n(m,\delta)=\min\{\epsilon\in(0,1):m^{\mathrm{UC}}_{\mathcal{H}_n}(\epsilon,\delta)\le m\}$, then for every $\delta\in(0,1)$ and every distribution $\mathcal{D}$, with probability at least $1-\delta$ over $S\sim\mathcal{D}^m$, $|L_\mathcal{D}(h)-L_S(h)|\le\epsilon_n(m,w(n)\delta)$ holds simultaneously for every $n$ for which the minimum defining $\epsilon_n(m,w(n)\delta)$ exists and every $h\in\mathcal{H}_n$ (Shalev-Shwartz and Ben-David, 2014, §7.2, Theorem 7.4, pp. 86–87).
- Prove that for every $h\in\mathcal{H}$, every $m\ge1$ and every $t\ge0$, $\mathbb{P}_{S\sim\mathcal{D}^m}\big(|L_S(h)-L_\mathcal{D}(h)|\ge t\big)\le2e^{-2mt^2}$ ([Two-sided Hoeffding inequality for averages of bounded variables](../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)).
- Prove that every singleton class $\{h\}$ has the uniform convergence property with sample complexity $m^{\mathrm{UC}}_{\{h\}}(\epsilon,\delta)=\lceil\ln(2/\delta)/(2\epsilon^2)\rceil$, and that in the notation of the Theorem 7.4 step, with this sample complexity, its function satisfies $\epsilon(m,\delta)=\sqrt{\ln(2/\delta)/(2m)}$ for every $m$ and $\delta$ with $\ln(2/\delta)<2m$ (Shalev-Shwartz and Ben-David, 2014, §7.3, p. 89).
- Prove that for $w(h)=2^{-|h|}$, $\sqrt{\ln(2/(w(h)\delta))/(2m)}=\sqrt{(|h|\ln2+\ln(2/\delta))/(2m)}\le\sqrt{(|h|+\ln(2/\delta))/(2m)}$ (Shalev-Shwartz and Ben-David, 2014, §7.3, proof of Theorem 7.7, p. 90).
- Prove that every $h$ with $|h|\ln2+\ln(2/\delta)\ge2m$ satisfies $L_\mathcal{D}(h)\le1\le\sqrt{(|h|+\ln(2/\delta))/(2m)}$ (not covered in Shalev-Shwartz and Ben-David, 2014, §7.3, proof of Theorem 7.7, p. 90).

## Depends on

None.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Uniform convergence property and eps-representative samples](agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 7.7. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Author copy of Shalev-Shwartz and Ben-David (2014), `understanding-machine-learning-theory-algorithms.pdf`, SHA-256 5ad0c69c922e47e423f6b469e8cfbaf07beae6933185af746b670911a8d163f2, read; the step locators follow its printed pages.
