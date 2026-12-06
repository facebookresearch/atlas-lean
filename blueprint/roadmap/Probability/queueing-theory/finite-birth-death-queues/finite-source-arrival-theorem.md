# Arrival theorem for the finite-source queue

In the finite-source (machine-repair) queue with $N$ machines, a machine that is about to fail sees the other failed machines distributed according to the stationary law of the same queue with $N-1$ machines. Thus observing failures is not the same as inspecting the system at a stationary time.

## Setting

Fix an integer $N\ge 1$ and rates $\lambda>0$, $\mu>0$. As in [Finite-capacity and finite-source single-server queue models](finite-birth-death-queue.md), each of $N$ machines works for an exponential time of rate $\lambda$, then fails and joins a single repair facility, which repairs one machine at a time at rate $\mu$. Let $X_N(t)\in\{0,1,\dots,N\}$ be the number of failed machines (waiting or in repair) at time $t$. Then $X_N$ is a birth-death chain on $\{0,\dots,N\}$ with

$$
q(n,n+1)=(N-n)\lambda \quad (0\le n\le N-1), \qquad q(n,n-1)=\mu \quad (1\le n\le N),
$$

and no other off-diagonal rates. Write $\rho=\lambda/\mu>0$. By [Blocking and throughput of finite-capacity and finite-source queues](stationary-law-of-finite-birth-death-queue.md), the chain is irreducible on a finite state space and has the unique stationary law

$$
\pi_N(n)=\frac{1}{Z_N}\,\frac{N!}{(N-n)!}\,\rho^{n}, \qquad Z_N=\sum_{k=0}^{N}\frac{N!}{(N-k)!}\,\rho^{k}, \qquad 0\le n\le N.
$$

Since every term of $Z_N$ is positive and the $k=0$ term equals $1$, we have $Z_N\ge 1$ and $\pi_N(n)>0$ for every $n$. The same formula with $N$ replaced by $M=N-1\ge 0$ defines $\pi_{N-1}$ on $\{0,\dots,N-1\}$; for $M=0$ it gives $Z_0=1$ and $\pi_0=\delta_0$, the law of the system with no machines.

**Arrival (failure-epoch) law.** A failure is an up-jump $n\to n+1$ of $X_N$; just before it, the failing machine sees $n$ other failed machines. In stationarity the failure flux out of state $n$ is $(N-n)\lambda\,\pi_N(n)$. The *arrival law* is this flux normalized:

$$
a_N(n)=\frac{(N-n)\lambda\,\pi_N(n)}{\Lambda_N}, \qquad 0\le n\le N-1, \qquad \Lambda_N=\sum_{m=0}^{N-1}(N-m)\lambda\,\pi_N(m).
$$

The state $n=N$ is excluded because no machine is working there, so its failure flux is $0$. The denominator is positive: the $m=0$ term is $N\lambda\,\pi_N(0)>0$ because $N\ge 1$. The number $\Lambda_N$ is the stationary failure rate, equal to the throughput.

## Statement

**Theorem.** Let $N\ge 1$, $\lambda>0$, $\mu>0$. Then for every $n\in\{0,1,\dots,N-1\}$,

$$
a_N(n)=\pi_{N-1}(n).
$$

Moreover

$$
\Lambda_N=\lambda\bigl(N-\mathbb{E}_{\pi_N}[X_N]\bigr)=\mu\bigl(1-\pi_N(0)\bigr)=\frac{N\lambda\,Z_{N-1}}{Z_N}>0.
$$

**Calendar time versus arrival sampling.** The distribution $\pi_N$ is the stationary calendar-time law. The law $a_N$ samples the state only at failure epochs, which happen more often when more machines are working. The two laws differ in general. For $N=1$, the arrival law is $a_1=\pi_0=\delta_0$: the single machine always fails into an empty repair facility. In calendar time, however, the facility is busy with probability $\pi_1(1)=\rho/(1+\rho)>0$.

## Proof

Fix $0\le n\le N-1$. The key identity is

$$
(N-n)\,\frac{N!}{(N-n)!}=\frac{N!}{(N-1-n)!}=N\cdot\frac{(N-1)!}{(N-1-n)!}.
$$

Multiply by $\lambda\rho^{n}/Z_N$:

$$
(N-n)\lambda\,\pi_N(n)=\frac{N\lambda}{Z_N}\cdot\frac{(N-1)!}{(N-1-n)!}\,\rho^{n}=\frac{N\lambda\,Z_{N-1}}{Z_N}\,\pi_{N-1}(n).
$$

Summing over $n=0,\dots,N-1$ and using $\sum_{n=0}^{N-1}\pi_{N-1}(n)=1$ gives $\Lambda_N=N\lambda Z_{N-1}/Z_N$, which is positive. Dividing the displayed identity by $\Lambda_N$ gives $a_N(n)=\pi_{N-1}(n)$.

For the other two expressions of $\Lambda_N$: since $(N-n)\pi_N(n)=0$ at $n=N$, we have $\Lambda_N=\lambda\sum_{n=0}^{N}(N-n)\pi_N(n)=\lambda(N-\mathbb{E}_{\pi_N}[X_N])$. The detailed-balance relations from the stationary-law page are $(N-n)\lambda\,\pi_N(n)=\mu\,\pi_N(n+1)$ for $0\le n\le N-1$. Summing them gives $\Lambda_N=\mu\sum_{n=1}^{N}\pi_N(n)=\mu(1-\pi_N(0))$.

For $N=1$, the set $\{0,\dots,N-1\}$ is $\{0\}$, so $a_1(0)=1$, which is $\pi_0=\delta_0$. Separately, $\pi_1(1)=\rho/Z_1=\rho/(1+\rho)$. $\blacksquare$

## Remarks

- The proof uses only the birth factor $(N-n)$ of the product form. The repair rates enter $a_N$ and $\pi_{N-1}$ in the same way, so they cancel.
- Here the observation law is defined by stationary failure flux. The identity with the reduced population is the single-repairer instance of the closed-network arrival theorem of Sevcik and Mitrani; the factorial calculation above derives it directly.

## Depends on

- [Finite-capacity and finite-source queues](finite-birth-death-queue.md)
- [Blocking and stationary throughput](stationary-law-of-finite-birth-death-queue.md)

## Proof depends on

- [Finite-capacity and finite-source queues](finite-birth-death-queue.md)
- [Blocking and stationary throughput](stationary-law-of-finite-birth-death-queue.md)

## Sources

- S. S. Lavenberg and M. Reiser, [“Stationary state probabilities at arrival instants for closed queueing networks with multiple types of customers”](https://doi.org/10.2307/3213214), *Journal of Applied Probability* 17 (1980), 1048–1061. The freely readable abstract states the **distributional** one-fewer-customer identity for closed product-form networks. M. Tribastone, [*Queueing Networks*, slide 20, “Arrival theorem”](https://www.pst.ifi.lmu.de/Lehre/fruhere-semester/sose-2012/perfmod/04-queueing-networks.pdf#page=20), states it in single-population notation. In this application a machine alternates between independent operation (a delay station) and the single repairer. The theorem is applied just before entry to repair; restricting the reduced network state to the repair station gives $\pi_{N-1}$. The factorial proof derives that marginal and its normalizing constant directly.
- K. C. Sevcik and I. Mitrani, [“The Distribution of Queuing Network States at Input and Output Instants”](https://doi.org/10.1145/322248.322257), *Journal of the ACM* 28 (1981), 358–371.
