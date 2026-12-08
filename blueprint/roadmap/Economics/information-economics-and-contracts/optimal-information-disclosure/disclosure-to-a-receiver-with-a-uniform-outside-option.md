# Disclosure to a receiver with a uniform outside option

A *prospect* is drawn from a finite set $P = \{1, \dots, N\}$, prospect $i$ with probability $p_i > 0$, where $\sum_{i \in P} p_i = 1$. Prospect $i$ has *profit* $\pi_i \in \mathbb{R}$ to the Sender and *value* $v_i \in [0, 1]$ to the Receiver.

A *disclosure rule* $\langle \sigma, S \rangle$ is a finite set $S$ of signals and a map $\sigma : P \to \Delta(S)$, where $\sigma_s(i)$ is the probability that signal $s$ is shown when prospect $i$ is realized. Signal $s$ is sent with total probability $q_s = \sum_{i \in P} p_i \sigma_s(i)$, and for $q_s > 0$ its *posterior payoffs* are

$$
\mathbb{E}[\pi \mid s] = \frac{1}{q_s} \sum_{i \in P} p_i \sigma_s(i)\, \pi_i , \qquad \mathbb{E}[v \mid s] = \frac{1}{q_s} \sum_{i \in P} p_i \sigma_s(i)\, v_i .
$$

The Sender commits to the rule, a prospect is drawn, a signal is drawn from $\sigma(i)$ and shown to the Receiver, and the Receiver, who privately observes an outside option $r$ drawn uniformly from $[0, 1]$ independently of the prospect and the signal, accepts if and only if $\mathbb{E}[v \mid s] \ge r$. Accepting gives the Sender $\pi_i$ and the Receiver $v_i - r$; rejecting gives both $0$. Given signal $s$ the Receiver accepts with probability $\mathbb{E}[v \mid s]$, so the Sender's and the Receiver's expected payoffs are

$$
U_S(\sigma) = \sum_{s \in S : q_s > 0} q_s\, \mathbb{E}[\pi \mid s]\, \mathbb{E}[v \mid s], \qquad U_R(\sigma) = \sum_{s \in S : q_s > 0} q_s\, \tfrac12 \mathbb{E}[v \mid s]^2 .
$$

A disclosure rule is *profit-maximizing* if it maximizes $U_S$ over all disclosure rules. The *pool* of a signal $s$ is $P_s = \{i \in P : \sigma_s(i) > 0\}$.

Two points $(\pi, v)$ and $(\pi', v')$ of $\mathbb{R}^2$ are *ordered* if $(\pi, v) \le (\pi', v')$ or $(\pi', v') \le (\pi, v)$ componentwise, and *unordered* if $(\pi, -v) \le (\pi', -v')$ or $(\pi', -v') \le (\pi, -v)$. They are *strictly ordered* if they are ordered and not unordered, and *strictly unordered* if they are unordered and not ordered. Two prospects, or two signals, are (strictly) ordered or unordered when their payoffs, or posterior payoffs, are.

## Depends on

None: the definition introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section III (Definition 1, the timing, the Receiver's acceptance rule with a uniform outside option, and the payoffs (1) and (2)) and Section IV (Definitions 2 and 3). Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
