# Conditional law of the visible units

For a binary RBM with score $s(v,h)$ (`score`), the
conditional Gibbs mass of the visible vector $v \in \{0,1\}^m$ given the hidden vector
$h \in \{0,1\}^k$ is $\exp s(v,h) \big/ \sum_{v' \in \{0,1\}^m} \exp s(v',h)$.
