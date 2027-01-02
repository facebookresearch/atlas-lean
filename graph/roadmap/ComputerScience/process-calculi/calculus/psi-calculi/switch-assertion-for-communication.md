# Switching the assertion for a communication partner’s output

Work in a psi-calculus with valid parameters. For agents $P,Q,R$, choose frame representatives $\mathcal F(X)=(\nu\tilde b_X)\Psi_X$ with $\tilde b_X\#X$ for $X\in\{P,Q,R\}$. A name list is fresh for a tuple if none of its entries is in the support of any component; for another name list this means disjointness.

Write $U\dot\sim_\Theta V$ if $(\Theta,U,V)$ belongs to a relation on assertions and pairs of agents that is symmetric in the agents and closed under composing the environment with any assertion. At every related triple $(\Gamma,X,Y)$, the frames $\Gamma\otimes\mathcal F(X)$ and $\Gamma\otimes\mathcal F(Y)$ must entail the same conditions, and every transition of $X$ under $\Gamma$ whose action binds no name in the support of $\Gamma$ or $Y$ must be matched by $Y$ under $\Gamma$ with the same action and with the derivatives related under $\Gamma$. The bound names of an output are its extruded names; input and silent actions bind none.

Suppose $P\dot\sim_{\Psi\otimes\Psi_R}Q$ and

$$
\begin{aligned}
\Psi\otimes\Psi_R&\rhd P\xrightarrow{\underline M N}P',\\
\Psi\otimes\Psi_P&\rhd R\xrightarrow{\overline K(\nu\tilde a)N}R',\\
\Psi\otimes\Psi_P\otimes\Psi_R&\vdash K\mathrel{\dot{\leftrightarrow}}M,\\
\tilde b_R&\#\tilde b_P,\tilde b_Q,\Psi,P,Q,R,K,\\
\tilde b_Q&\#\Psi,R,P,Q,M,\\
\tilde b_P&\#R,M,\Psi.
\end{aligned}
$$

Here $\underline M N$ is the input of $N$ on subject $M$, $\overline K(\nu\tilde a)N$ is the output of $N$ on subject $K$ with extruded names $\tilde a$, and $\dot{\leftrightarrow}$ denotes channel equivalence. Then some term $K'$ satisfies

$$
\begin{aligned}
\Psi\otimes\Psi_Q&\rhd R\xrightarrow{\overline{K'}(\nu\tilde a)N}R',\\
\Psi\otimes\Psi_Q\otimes\Psi_R&\vdash K'\mathrel{\dot{\leftrightarrow}}M,\\
\tilde b_R&\#K'.
\end{aligned}
$$

The output’s extruded names bind in the object and derivative, which are read up to simultaneous alpha-conversion.

## Depends on

- [Psi-calculi: parameters, requisites, frames and agents](psi-calculus-parameters-and-agents.md)
- [Labelled transition semantics of psi-calculus agents](labelled-transitions-of-psi-calculus-agents.md)

## Proof depends on

- [A visible transition has a channel-equivalent subject fresh for a prescribed set](fresh-channel-equivalent-subject.md)
- [An output transition permits a channel-equivalent subject](rewrite-output-subject.md)
- [Strong bisimilarity is invariant under equivalent assertions](bisimilarity-under-equivalent-assertions.md)

## Sources

- J. Bengtson, M. Johansson, J. Parrow and B. Victor, "Psi-calculi: a framework for mobile processes with nominal data and logic", Logical Methods in Computer Science 7(1:11) (2011), doi:10.2168/LMCS-7(1:11)2011, §5.1, Definition 5.1, p. 32; §5.2, Lemma 5.11, output form, pp. 36–37.
