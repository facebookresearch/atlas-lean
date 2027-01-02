# Fixpoint partition of a set system of degree at most two

Let $\alpha$ and $\beta$ be types with decidable equality, let $T(u)$ be a finite subset of $\beta$ for each $u \in \alpha$, and let $U \subseteq \alpha$ and $L \subseteq \beta$ be finite sets such that every $j \in L$ lies in $T(u)$ for at most two $u \in U$.

Then there are finite sets $U_1, U_2, U_3 \subseteq \alpha$ and $E_1, E_2, E_3 \subseteq \beta$ such that:

- $U_1, U_2, U_3$ are pairwise disjoint and $U_1 \cup U_2 \cup U_3 = U$;
- $E_1, E_2, E_3$ are pairwise disjoint and $E_1 \cup E_2 \cup E_3 = L$;
- $|E_2| \le |U_2|$ and $|U_3| \le |E_3|$;
- $T(u) \cap (E_1 \cup E_3) = \emptyset$ for every $u \in U_1 \cup U_2$;
- $|T(u) \cap E_3| \ge 2$ for every $u \in U_3$.
