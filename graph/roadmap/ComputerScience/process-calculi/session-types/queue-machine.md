# Queue machines

A queue machine is a tuple $M=(Q,\Sigma,\Gamma,\triangleleft,s,\delta)$, where $Q$ is a finite state set with initial state $s\in Q$, $\Gamma$ is a finite queue alphabet, $\Sigma\subseteq\Gamma$ is the input alphabet, $\triangleleft\in\Gamma\setminus\Sigma$ is the initial queue marker, and $\delta:Q\times\Gamma\to Q\times\Gamma^*$ is a total function. For any alphabet $A$, write $A^*$ for its finite words, including the empty word $\varepsilon$, and use juxtaposition for concatenation. A configuration is a pair $(q,w)\in Q\times\Gamma^*$; the initial configuration on input $\gamma\in\Sigma^*$ is $(s,\gamma\triangleleft)$. For $q,q'\in Q$ and $w,w'\in\Gamma^*$, define $(q,w)\to_M(q',w')$ exactly when there are $a\in\Gamma$ and $\alpha,\beta\in\Gamma^*$ with $w=a\alpha$, $\delta(q,a)=(q',\beta)$, and $w'=\alpha\beta$. Thus every nonempty queue gives one successor, and an empty queue gives none.

## Depends on

None.

## Proof depends on

None.

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3 (2023), doi:10.46298/lmcs-19(1:3)2023, arXiv:2111.11984v6, Definition 5.1, p. 3:28.
