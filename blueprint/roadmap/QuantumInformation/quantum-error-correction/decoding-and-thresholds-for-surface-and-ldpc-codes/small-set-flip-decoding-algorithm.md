# Small-set-flip decoding algorithm for quantum expander codes

Small-set-flip is a local iterative decoder for CSS quantum expander codes that decodes $X$ and $Z$ errors independently by repeatedly flipping a subset $F$ inside a single dual stabilizer generator whenever doing so strictly decreases the Hamming weight of the syndrome, choosing the flip that maximizes the decrease per flipped qubit.

Let $\mathcal{C} = \mathrm{HGP}(H, H)$ be a quantum expander code built from a $(d_V, d_C)$-biregular two-sided $(\gamma, \delta)$-expander ($\delta < 1/6$) with $X$-check matrix $H_X$ (rows indexed by generators $g \in \mathcal{G}_X$) and $Z$-check matrix $H_Z$ (rows indexed by $\mathcal{G}_Z$). Because $\mathcal{C}$ is CSS, $X$-errors (detected by $\sigma_Z = H_Z e_X$) and $Z$-errors (detected by $\sigma_X = H_X e_Z$) are decoded symmetrically and independently.

Given an $X$-syndrome $\sigma \in \mathbb{F}_2^{|\mathcal{G}_Z|}$, the *small-set-flip decoding algorithm* (Leverrier–Tillich–Zémor 2015) initializes $\hat{e} = 0$, $\sigma_0 = \sigma$, and at iteration $t = 0, 1, \dots$ searches over all $X$-generators $g \in \mathcal{G}_X$ and all subsets $F \subseteq \operatorname{supp}(g)$ (there are at most $2^{d_V + d_C} = O(1)$ subsets per generator) for pairs $(g, F)$ with $F \neq \emptyset$ and

$$
|\sigma_t| - |\sigma_t \oplus H_Z \mathbf{1}_F| > 0,
$$

where $|\cdot|$ denotes Hamming weight, and among them chooses one maximizing $(|\sigma_t| - |\sigma_t \oplus H_Z \mathbf{1}_F|)/|F|$ (Leverrier–Tillich–Zémor 2015, Section 3). If such a subset $F$ exists, the decoder updates $\hat{e} \leftarrow \hat{e} \oplus \mathbf{1}_F$ and $\sigma_{t+1} = \sigma_t \oplus H_Z \mathbf{1}_F$; otherwise it terminates and outputs $\hat{e}$. Because $|\sigma_t|$ decreases by at least $1$ at every step, termination occurs in at most $|\sigma_0| = O(n)$ iterations, each inspecting only a constant-size neighborhood of previously modified checks (yielding $O(n)$ sequential runtime using a queue of active generators).

## Depends on

- [Quantum expander codes from hypergraph products of expander graphs](quantum-expander-codes.md)
- [Error syndrome of a stabilizer code](../stabilizer-formalism/error-syndrome.md)

## Proof depends on

None.

## Sources

- A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, Proc. 56th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2015), 810–824, Section IV, Algorithm 1. <https://doi.org/10.1109/FOCS.2015.55>
