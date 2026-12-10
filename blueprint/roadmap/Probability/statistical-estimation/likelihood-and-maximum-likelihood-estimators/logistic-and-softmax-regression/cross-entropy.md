# Cross-entropy of class scores

Let $C$ be a nonempty finite set of classes. The
cross-entropy of class scores $z \in \mathbb{R}^C$ on a label $y \in C$ is

$$\ell_y(z) = \log \sum_{c \in C} e^{z_c} - z_y.$$
