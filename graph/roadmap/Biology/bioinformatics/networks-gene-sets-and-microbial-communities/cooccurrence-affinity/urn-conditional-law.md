# Co-occurrence counts follow the extended hypergeometric law

Let $m_A, m_B \le N$ and
$0 < p_1, p_2 < 1$. In the urn model on $N$ sites, where species $A$ occupies a uniformly random set
of $m_A$ sites and species $B$ then occupies each site independently, with probability $p_1$ where
$A$ is present and $p_2$ where it is not, let $X = |A \cap B|$ be the number of sites that both
species occupy, and let $\alpha = \log\frac{p_1(1-p_2)}{p_2(1-p_1)}$. For a real $a$ and a natural
number $k$ let $Q_a(k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
for $L \le k \le U$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and $0$ for other
$k$. Then:

- the masses of the urn model sum to $1$;
- for every $k$, $P(X = k \mid |B| = m_B)$, the probability of $X = k$ and $|B| = m_B$ divided by
  that of $|B| = m_B$, is $Q_\alpha(k)$;
- for $0 < q_1, q_2 < 1$ with $\log\frac{q_1(1-q_2)}{q_2(1-q_1)} = \alpha$, the urn model with $q_1$
  and $q_2$ in place of $p_1$ and $p_2$ has the same conditional probabilities
  $P(X = k \mid |B| = m_B)$;
- for $0 < q_1, q_2 < 1$, in the urn model with the roles of the species swapped, where $B$ occupies
  a uniformly random set of $m_B$ sites and $A$ then occupies each site independently, with
  probability $q_1$ where $B$ is present and $q_2$ where it is not, $P(X = k \mid |A| = m_A)$ is
  $Q_{\alpha'}(k)$ for every $k$, with $\alpha' = \log\frac{q_1(1-q_2)}{q_2(1-q_1)}$.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter", (1) and (2), which states, for this urn model, that the conditional distribution of $X$ given $m_B$ is the extended hypergeometric distribution (2), that it depends on $p_1$ and $p_2$ only through the log odds ratio (1), and that it is the same with the roles of the two species reversed; the proofs are derived here.
