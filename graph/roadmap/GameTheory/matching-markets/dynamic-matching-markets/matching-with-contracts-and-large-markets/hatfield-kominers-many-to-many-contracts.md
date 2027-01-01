# Many-to-many matching with contracts

In many-to-many matching with contracts, substitutable preferences guarantee stable outcomes with lattice structure, and in sufficiently rich markets substitutability is the maximal domain on which existence is guaranteed.

**Setting.** Finite sets $D$ of doctors and $H$ of hospitals and a finite set $X$ of contracts, each naming one doctor and one hospital; several contracts may name the same pair and agents may sign several contracts. Each agent $f$ has a strict preference over subsets of $X_f$, its contracts, inducing a choice function $C_f$ and rejections $R_f(Y)=Y_f\setminus C_f(Y)$. The preference is substitutable if $Y\subseteq Y'$ implies $R_f(Y)\subseteq R_f(Y')$, and satisfies the law of aggregate demand if $Y\subseteq Y'$ implies $|C_f(Y)|\le|C_f(Y')|$. An outcome $A\subseteq X$ is stable if $C_f(A)=A_f$ for every agent $f$ and there is no nonempty $Z\subseteq X\setminus A$ with $Z_f\subseteq C_f(A\cup Z)$ for every agent $f$ named in $Z$.

**Theorem (Hatfield and Kominers 2017).** (i) If every agent's preference is substitutable, a stable outcome exists; stable outcomes correspond to fixed points of a monotone operator on a complete lattice, whose extremal fixed points give a doctor-optimal and a hospital-optimal stable outcome. (ii) If in addition all preferences satisfy the law of aggregate demand, each agent signs the same number of contracts in every stable outcome. (iii) If some agent's preference is not substitutable, then after a suitable extension of the market by further agents and contracts there exist substitutable preferences for the other agents under which no stable outcome exists. In a fixed market this can fail: if the only hospital has one contract with each of two doctors and wants only both together, a stable outcome exists for all preferences of the doctors.

## Expansion

- Define $\Phi(X^D,X^H)=(X\setminus R_H(X^H),X\setminus R_D(X^D))$ with $R_D$, $R_H$ the unions of rejections on each side; substitutability makes $\Phi$ monotone for the order raising the first and lowering the second coordinate.
- Stable outcomes are the sets $X^D\cap X^H$ at fixed points; Tarski's theorem gives existence and extremal fixed points.
- Under the law of aggregate demand, compare extremal fixed points to get the rural-hospitals conclusion.
- From a failure of substitutability, extend the market by substitutable partners whose interaction rules out every candidate outcome.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hatfield and Kominers, Contract design and stability in many-to-many matching, Games and Economic Behavior 101 (2017)](https://www.sciencedirect.com/science/article/pii/S0899825616000051)
- Related record (a different paper by Hatfield, Kominers and Westkamp, not the source of this theorem): [Stability, Strategy-Proofness, and Cumulative Offer Mechanisms, SSRN 2017](https://doi.org/10.2139/ssrn.3120463)
