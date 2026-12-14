# Dembo et al.: the private attack is the worst attack on longest-chain protocols

For proof-of-work, Ouroboros/Snow White proof-of-stake and Chia proof-of-space longest-chain protocols in a continuous-time model with network delay $\Delta$, persistence and liveness hold whenever Nakamoto's private double-spend attack fails, so its threshold is the exact security threshold.

**Theorem (Dembo, Kannan, Tas, Tse, Viswanath, Wang and Zeitouni, 2020).** Consider the following continuous-time model, which excludes the cryptographic aspects of the protocols and assumes ideal sources of randomness. Blocks form a tree rooted at a genesis block. Honest blocks are mined at total rate $\lambda_h = (1 - \beta)\lambda$, by a Poisson process independent of the adversary, each appended to the tip of a longest chain in the miner's current view. Adversary blocks arrive at rate $\lambda_a = \beta\lambda$ and are appended as follows: in the *proof-of-work* model, by a Poisson process, each to one parent of the adversary's choice; in the *Praos/Snow White proof-of-stake* model, by a Poisson process, each simultaneously to every block of the current tree; in the *Chia proof-of-space* model, by independent Poisson processes of rate $\lambda_a$, one at each block of the current tree. The adversary knows all past mining times, may delay the delivery of every block to each honest node by at most $\Delta$, may release its blocks whenever it chooses, and may break ties between longest chains. A protocol achieves *persistence* with parameter $\tau$ if a transaction in a block mined more than $\tau$ time before the tip of an honest node's main chain stays confirmed in the same ledger position at all honest nodes, and *liveness* with parameter $u$ if a transaction received by all honest nodes for more than time $u$ appears in the same place in the ledgers of all honest nodes forever. Then, for every $\varepsilon > 0$ and $\sigma > 0$, each transaction satisfies persistence with $\tau = \sigma$ and liveness with $u = \sigma$ with probability at least $1 - e^{-\Omega(\sigma^{1 - \varepsilon})}$, provided

$$
\beta < \frac{1 - \beta}{1 + (1 - \beta)\lambda\Delta} \quad \text{for the proof-of-work and Praos/Snow White models}, \qquad e\beta < \frac{1 - \beta}{1 + (1 - \beta)\lambda\Delta} \quad \text{for the Chia model}.
$$

These conditions say that Nakamoto's private attack, in which the adversary grows its own chain or tree in secret, is slower than the honest chain. The constants in $\Omega(\cdot)$ depend on $\lambda$, $\Delta$, $\beta$ and $\varepsilon$, and the Poisson hypotheses are part of the model for each of the three settings. These are properties of the idealized mathematical model, not guarantees of a deployed protocol: the threshold concerns the race between honest chain growth under worst-case forking and the adversary's private chain or tree, and persistence and liveness are the probabilistic properties defined above. In the fully decentralized regime in the fully decentralized regime the honest chain grows at rate $\lambda_h/(1 + \lambda_h\Delta)$ under worst-case forking, while the private adversary chain grows at rate $\lambda_a$ in the first two models and $e\lambda_a$ in the Chia model.

## Expansion

The proof partitions the block tree into the fictitious chain of honest blocks and adversary subtrees, each rooted at an honest block and otherwise made of adversary blocks; any attack is then a race between several adversary subtrees and this honest chain, and each subtree grows no faster than the private-attack chain. An honest block is a *Nakamoto block* if no adversary subtree rooted before it ever catches up with the honest chain after that block; every Nakamoto block, and the prefix of the longest chain up to it, remains in the longest chain of every honest node from $\Delta$ after its mining time onward. Persistence and liveness then reduce to showing that, below the private-attack threshold, each honest block is a Nakamoto block with probability bounded away from zero for every adversary strategy, and bootstrapping this to show that a window of length $t$ without a Nakamoto block has probability at most $e^{-\Omega(t^{1 - \varepsilon})}$, using tail estimates for the growth of the adversary subtrees.

Key unstated prerequisites needed before this node is ready for formalization:

- The continuous-time block-tree process with Poisson mining, $\Delta$-bounded delivery and a causal adaptive adversary, for each of the three adversary models.
- The growth rate $\lambda_h/(1 + \lambda_h\Delta)$ of the honest chain under worst-case delays, and the growth rates of private adversary chains and trees, including the factor $e$ for independent mining at every block.
- Blocktree partitioning, the definition of Nakamoto blocks for general $\Delta$, and the theorem that Nakamoto blocks stabilize.
- Tail bounds for the absence of Nakamoto blocks over long windows and their translation into persistence and liveness.

## Depends on

- [Garay–Kiayias–Leonardos: common prefix and chain quality of the Bitcoin backbone](garay-kiayias-leonardos-bitcoin-backbone.md)
- [Pass–Seeman–Shelat: Nakamoto's blockchain protocol with $\Delta$-bounded message delays](pass-seeman-shelat-asynchronous-blockchain.md)

## Proof depends on

- [Garay–Kiayias–Leonardos: common prefix and chain quality of the Bitcoin backbone](garay-kiayias-leonardos-bitcoin-backbone.md)
- [Pass–Seeman–Shelat: Nakamoto's blockchain protocol with $\Delta$-bounded message delays](pass-seeman-shelat-asynchronous-blockchain.md)

## Sources

- Amir Dembo, Sreeram Kannan, Ertem Nusret Tas, David Tse, Pramod Viswanath, Xuechao Wang and Ofer Zeitouni, "Everything is a race and Nakamoto always wins", *Proceedings of the 2020 ACM SIGSAC Conference on Computer and Communications Security (CCS 2020)*, 2020, 859–878, [https://doi.org/10.1145/3372297.3417290](https://doi.org/10.1145/3372297.3417290) (the security theorems for the proof-of-work, Praos/Snow White and Chia models).
- Amir Dembo, Sreeram Kannan, Ertem Nusret Tas, David Tse, Pramod Viswanath, Xuechao Wang and Ofer Zeitouni, "Everything is a race and Nakamoto always wins", [arXiv:2005.10484v4](https://arxiv.org/abs/2005.10484v4) (Section 2 for the models; Definitions 3.1 and 3.5 and Theorem 3.2 for blocktree partitioning and Nakamoto blocks; Section 4.1, Definition 4.1 and Theorems 4.2 and 4.3 for the security results; Lemma 4.4 for the reduction to Nakamoto blocks).
