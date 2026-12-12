# The type of a variable in a context

In a context $\Gamma$ of length $n$, the type of the
variable $i$ is its declared type shifted into scope $n$: for the newest declaration
$\Gamma', x{:}A$ it is $A$ with its free variables shifted up by one, and for an older variable
it is the type of that variable in $\Gamma'$, shifted up by one.
