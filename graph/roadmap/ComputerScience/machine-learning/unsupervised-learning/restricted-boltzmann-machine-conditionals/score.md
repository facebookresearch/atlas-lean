# Score of a restricted Boltzmann machine

For visible biases $a \in \mathbb{R}^m$, hidden
biases $b \in \mathbb{R}^k$, weights $W \in \mathbb{R}^{m \times k}$ and binary vectors
$v \in \{0,1\}^m$, $h \in \{0,1\}^k$, the RBM score is minus the energy
$E(v,h) = -a^\top v - b^\top h - v^\top W h$, that is $\sum_i a_i v_i + \sum_j b_j h_j + \sum_{i,j}
v_i W_{ij} h_j$.
