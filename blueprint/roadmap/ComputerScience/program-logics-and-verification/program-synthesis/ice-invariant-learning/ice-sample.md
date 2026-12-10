# ICE samples and consistency

Fix a domain $D$ of states and a concept class $\mathcal H\subseteq 2^D$. A target consists of sets $P,N\subseteq D$ and implications $R\subseteq D\times D$. A set $H\subseteq D$ is a correct hypothesis exactly when $H\in\mathcal H$, $P\subseteq H$, $N\cap H=\varnothing$, and $H$ is closed under $R$. An ICE sample consists of finite subsets $E\subseteq P$, $C\subseteq N$ and $I\subseteq R$. A hypothesis $H\in\mathcal H$ is consistent with the sample when

$$
E\subseteq H,\qquad C\cap H=\varnothing,\qquad
\forall (x,y)\in I.\ x\in H\Rightarrow y\in H.
$$

Sample consistency checks $E,C,I$; target correctness checks $P,N,R$.

## Expansion

Statement prerequisites:

No separate prerequisite page; the objects used are specified above.

Proof prerequisites:

Definition only.

## Sources

- Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider, [*ICE: A Robust Framework for Learning Invariants*](https://madhu.cs.illinois.edu/CAV14ice.pdf), CAV 2014, §3, “ICE-learning” and “Iterative ICE-learning” (target and sample), and “Convergence” immediately before Lemma 1 (sample consistency).
