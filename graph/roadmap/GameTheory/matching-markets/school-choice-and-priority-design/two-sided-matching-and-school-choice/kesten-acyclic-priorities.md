# Kesten acyclicity

A priority structure is Kesten-acyclic if it contains no Kesten cycle: no two schools and three students whose priorities form a loop in which seats at the first school are scarce enough for the loop to bind.

**Setting.** A priority structure $(\succ,q)$ consists of finite sets $I$ of students and $S$ of schools, capacities $q_s\geq1$ and strict priority orders $\succ_s$ on $I$. For a school $s$ and a student $i$ let $U_s(i)=\{l\in I:l\succ_s i\}$ be the students with higher priority than $i$ at $s$.

**Definition (Kesten cycle and Kesten acyclicity).** A Kesten cycle of $(\succ,q)$ consists of distinct schools $a,b\in S$ and distinct students $i,j,k\in I$ such that

- (loop) $i\succ_a j\succ_a k$, $k\succ_b i$ and $k\succ_b j$;
- (scarcity) there is a possibly empty set $N_a\subseteq I\setminus\{i,j,k\}$ with $N_a\subseteq U_a(i)\cup\big(U_a(j)\setminus U_b(k)\big)$ and $|N_a|=q_a-1$.

The priority structure is Kesten-acyclic if it has no Kesten cycle.

**Remarks.**

- With unit capacities the scarcity condition holds with $N_a=\emptyset$, so acyclicity is a condition on the loop alone.
- Ergin's weaker notion uses the loop $i\succ_a j\succ_a k$, $k\succ_b i$ and scarcity via disjoint $N_a\subseteq U_a(j)\setminus\{i,j,k\}$, $N_b\subseteq U_b(i)\setminus\{i,j,k\}$ with $|N_a|=q_a-1$ and $|N_b|=q_b-1$; Kesten-acyclic structures are Ergin-acyclic.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Kesten, On two competing mechanisms for priority-based allocation problems, Journal of Economic Theory 127(1) (2006) 155-171: [publisher record](https://www.sciencedirect.com/science/article/pii/S0022053104002194).
