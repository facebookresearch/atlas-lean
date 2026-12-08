# Partial derivative in one weight

For a real function $f$ of the weight matrix, a weight matrix $W$, a network neuron $i$ and an input
or network neuron $j$, the Fréchet derivative of $f$ at $W$ applied to the matrix with $1$ in entry
$(i, j)$ and $0$ elsewhere, that is $\partial f/\partial W_{ij}$; by convention it is $0$ when $f$
is not differentiable at $W$. Composing an objective with the voltage response before applying this
definition gives a total derivative.
