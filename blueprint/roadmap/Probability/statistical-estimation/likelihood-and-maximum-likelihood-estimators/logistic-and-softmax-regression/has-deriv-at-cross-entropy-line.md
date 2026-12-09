# Directional derivative of the cross-entropy

Let $C$ be a nonempty finite set of classes,
$y \in C$, and $\ell_y(z) = \log \sum_{c \in C} e^{z_c} - z_y$ the cross-entropy of class scores
$z \in \mathbb{R}^C$ on $y$. For all $z, v \in \mathbb{R}^C$ the function
$t \mapsto \ell_y(z + t v)$ is differentiable at $t = 0$ with derivative

$$\sum_{c \in C} \operatorname{softmax}(z)_c\, v_c - v_y,$$

where $\operatorname{softmax}(z)_c = \frac{e^{z_c}}{\sum_{c' \in C} e^{z_{c'}}}$.
