# Conditional law of the hidden units

For a binary RBM with score $s(v,h)$ (`score`), the
conditional Gibbs mass of the hidden vector $h \in \{0,1\}^k$ given the visible vector
$v \in \{0,1\}^m$ is $\exp s(v,h) \big/ \sum_{h' \in \{0,1\}^k} \exp s(v,h')$.
