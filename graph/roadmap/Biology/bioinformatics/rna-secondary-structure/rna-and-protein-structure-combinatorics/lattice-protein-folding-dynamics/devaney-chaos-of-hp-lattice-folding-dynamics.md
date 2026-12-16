# Folding dynamics in the 2D HP lattice protein model

**Setting.** In the two-dimensional hydrophobic–hydrophilic (HP) square-lattice model, a protein of $\mathsf N+1$ residues is a lattice walk, encoded in *absolute encoding* by the directions $C=(C_1,\dots,C_{\mathsf N})\in(\mathbb Z/4\mathbb Z)^{\mathsf N}$ of its successive bonds. Folding at residue $|k|$ rotates the tail of the chain clockwise ($k>0$) or anticlockwise ($k<0$) by one quarter turn:

$$f_k(C)=\big(C_1,\dots,C_{|k|-1},f^{\operatorname{sign}k}(C_{|k|}),\dots,f^{\operatorname{sign}k}(C_{\mathsf N})\big),\qquad f(x)=x+1\pmod4,$$

and $k=0$ leaves $C$ unchanged. A folding process is a sequence $F=(F^n)_{n\ge0}\in[\![-\mathsf N,\mathsf N]\!]^{\mathbb N}$. On the phase space $\mathcal X=\mathfrak S_{\mathsf N}\times[\![-\mathsf N,\mathsf N]\!]^{\mathbb N}$, where $\mathfrak S_{\mathsf N}$ is the set of admissible conformations defined below, the dynamics is

$$X^{n+1}=G(X^n),\qquad G(C,F)=\big(f_{F^0}(C),\ \sigma(F)\big),$$

with $\sigma$ the shift. $G$ is a partial map: $G(C,F)$ lies in $\mathcal X$ exactly when $f_{F^0}(C)\in\mathfrak S_{\mathsf N}$, and $G$ is defined at those $(C,F)$ only. **Admissible conformations.** Let $p(C)=(X_0,\dots,X_{\mathsf N})$ be the lattice walk of $C$: $X_0=(0,0)$ and $X_{i+1}=X_i+(1,0),(0,-1),(-1,0),(0,1)$ according as $C_{i+1}=0,1,2,3$. A conformation $C$ is *self-avoiding* if the $\mathsf N+1$ points $X_0,\dots,X_{\mathsf N}$ are distinct. The admissible conformations are those of the source's $\mathrm{SAW}_3$ requirement: $\mathfrak S_{\mathsf N}$ is the set of $C\in(\mathbb Z/4\mathbb Z)^{\mathsf N}$ such that $C=f_{k_n}\circ\dots\circ f_{k_1}\big((0,\dots,0)\big)$ for some $n\ge1$ and $k_1,\dots,k_n\in[\![-\mathsf N,\mathsf N]\!]$ with every intermediate conformation $f_{k_i}\circ\dots\circ f_{k_1}\big((0,\dots,0)\big)$, $i\le n$, self-avoiding. So a conformation is admissible when it is reached from the straight chain through self-avoiding conformations only; this is a subset of the self-avoiding conformations (the source states that it is a proper subset of the conformations reachable through arbitrary intermediates). The source calls this set $\mathcal C_{\mathsf N}$ in Section 3.3 and writes $\mathfrak S_{\mathsf N}$ for it in the phase space of Section 3.4.

**Metric.** The metric is $d(X,\check X)=d_C+d_F$, where $\delta(a,b)=0$ if $a=b$ and $\delta(a,b)=1$ otherwise (so $\delta$ is the indicator of $a\ne b$, not the Kronecker delta), $d_C(C,\check C)=\sum_{k=1}^{\mathsf N}\delta(C_k,\check C_k)\,2^{\mathsf N-k}$ and $d_F(F,\check F)=\frac{9}{2\mathsf N}\sum_{k\ge0}|F^k-\check F^k|\,10^{-(k+1)}$.

## Remarks

- The source states that $G$ is continuous on $(\mathcal X,d)$ and that the folding process is chaotic in the sense of Devaney (topologically transitive, in fact strongly transitive, with dense periodic points, which implies sensitive dependence on initial conditions), sensitive with constant at least $2^{\mathsf N-1}$ and expansive with constant at least $1$, the folding map being a particular chaotic iteration $\tilde G_f$. As stated, these fail: $G$ is not defined on all of $\mathcal X$.
- In general, as the source recalls, the chaotic iterations of a map $f:\mathbb B^n\to\mathbb B^n$ are chaotic in Devaney's sense exactly when the iteration graph $\Gamma(f)$ is strongly connected.

## Expansion

The integer part of $d$ records which bond directions differ, weighting early bonds most heavily, since a change at bond $k$ moves the whole tail. The decimal part records how long two folding sequences agree. Transitivity comes from the shift: any target conformation and target sequence prefix can be reached by appending the right moves to any initial segment. Periodic points come from periodic folding sequences returning the chain to its start. Sensitivity is large because a single differing early fold rotates the entire tail, changing $d_C$ by at least $2^{\mathsf N-1}$. Structure prediction methods such as neural networks or genetic algorithms implicitly assume that the outcome of folding is a predictable function of the move sequence, and chaos of the dynamics limits how well such learners can generalize.

This sketch assumes that $G$ is defined on all of $\mathcal X$; it is not, and the claims it supports fail as stated.

## Sources

- Jacques M. Bahi, Nathalie Côté, Christophe Guyeux, Michel Salomon, "Protein Folding in the 2D Hydrophobic-Hydrophilic (HP) Square Lattice Model is Chaotic", arXiv:1608.05855 (2016), Section 3 (dynamical system $G$; Definition 7 and the $\mathrm{SAW}_3$ requirement in Section 3.3; metric $d$ and $\delta$ in Section 3.4), Section 4 (continuity, regularity, strong transitivity and the Devaney chaos theorem), Section 5 (characterization via strongly connected iteration graphs) and Section 6 (sensitivity constant $2^{\mathsf N-1}$, expansivity constant $1$), <https://doi.org/10.48550/arXiv.1608.05855>.
