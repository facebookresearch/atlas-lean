# Guarded BPA simulation in Greibach normal form

Fix a finite specification of guarded Basic Process Algebra (BPA) in Greibach normal form. A process is a finite word of process variables from the specification: it is either the empty word $\varepsilon$ or $X\cdot p$, with head variable $X$ and remaining word $p$. For each variable $X$ there is one equation

$$
X\triangleq\sum_{\ell\in L_X}\ell\cdot p_{X,\ell},
$$

where $L_X$ is a finite nonempty set of action labels and $p_{X,\ell}$ is the process word that follows action $\ell$ in that equation. The sum lists the action alternatives. Let $\odot$ denote word concatenation, so $\varepsilon\odot q=q$ and $(X\cdot p)\odot q=X\cdot(p\odot q)$.

**Transitions.** For each $a\in L_X$, there is a transition $X\cdot q\xrightarrow{a}p_{X,a}\odot q$. These are the only transitions; in particular, $\varepsilon$ has none.

**Simulation.** A binary relation $R$ on process words is a simulation if, whenever $(p,q)\in R$ and $p\xrightarrow{a}p'$, there is a word $q'$ such that $q\xrightarrow{a}q'$ and $(p',q')\in R$. Write $p\lesssim q$ when $(p,q)$ belongs to the greatest simulation. Thus the process on the right matches every transition of the process on the left, not conversely. In particular, $\varepsilon\lesssim q$ for every process word $q$.

## Sources

- Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>; [arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.3.1, pp. 9–10, for the Greibach form, transition rule and simulation relation.
