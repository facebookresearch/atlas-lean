# Mastery probabilities in Bayesian knowledge tracing

Fix an integer $j\ge 1$ and consider the first $j+1$ opportunities to use a
skill. At opportunity $i$, let $K_i\in\{0,1\}$ record mastery before the
response and let $O_i\in\{0,1\}$ record the response. The value $1$ means
learned for $K_i$ and correct for $O_i$.

For $p_0,\ell,g,s\in[0,1]$, use the joint path law of the normalized hidden
Markov model with initial mastery probability $P(K_1=1)=p_0$. In order $0,1$
for both rows and columns, the transition and emission matrices are

$$
A=\begin{pmatrix}1-\ell&\ell\\0&1\end{pmatrix},
\qquad B=\begin{pmatrix}1-g&g\\s&1-s\end{pmatrix}.
$$

The response is emitted before the learning transition. In state $0$ the
probability of a correct guess is $g$ and the probability of learning is
$\ell$. In state $1$ the probability of a slip is $s$ and there is no
forgetting. Given the state path, responses are independent.

In the notation of the linked joint distribution at horizon $j$, the state and
observation sets are $\{0,1\}$, the initial weights are $\pi(1)=p_0$ and
$\pi(0)=1-p_0$, the transition and emission weights are the entries of $A$ and
$B$, and $K_i=z_{i-1}$ and $O_i=x_{i-1}$ for $1\le i\le j+1$.

For a history $o_1,\ldots,o_j\in\{0,1\}$, let $H_i$ be the event that the
first $i$ responses match the history, for $0\le i\le j$, with $H_0$ the sure
event. For $P(H_j)>0$, define the mastery probabilities before observing
response $j$, after observing it but before learning, and after learning by

$$
p=P(K_j=1\mid H_{j-1}),\qquad q=P(K_j=1\mid H_j),\qquad
p'=P(K_{j+1}=1\mid H_j).
$$

At $j=1$ the prior is $p_0$. No conditional value is assigned to an impossible history.

## Depends on

- [Hidden Markov model](hmm.md)
- [Normalized hidden Markov model](../../hidden-markov-and-kalman-laws/observation-likelihood-normalization-for-hidden/normalized.md)
- [Hidden-path distribution of a normalized hidden Markov model](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/path-pmf.md)
- [Observation distribution given a hidden path](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/obs-pmf.md)
- [Joint distribution of a normalized hidden Markov model](../../hidden-markov-and-kalman-laws/joint-law-of-a-normalized-hidden-markov-model/joint-pmf.md)
- [Conditional Probability](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/conditional-probability.md)

## Proof depends on

None.

## Sources

- B. van de Sande, [*Properties of the Bayesian Knowledge Tracing Model*](https://jedm.educationaldatamining.org/index.php/JEDM/article/download/35/pdf_27), Journal of Educational Data Mining 5(2) (2013), 1–10, February 2017 revision, §2, p. 2, for the parameters, and §4, p. 5, (8)–(10), for the response history and timing. The paper's $L_{j-1}$ denotes mastery at response $j$.
- S. Särkkä, [*Bayesian Filtering and Smoothing*](https://users.aalto.fi/~ssarkka/pub/cup_book_online_20131111.pdf#page=71), Cambridge University Press, 2013, author's copy, §4.1, pp. 51–53, Definition 4.1, Properties 4.1–4.2 and (4.7)–(4.9), for the state and observation laws.
