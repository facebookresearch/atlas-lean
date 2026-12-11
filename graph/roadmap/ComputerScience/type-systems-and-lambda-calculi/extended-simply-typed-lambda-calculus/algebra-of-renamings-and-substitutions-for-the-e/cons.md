# Extension of a substitution

Given a term $a$ of type $A$ in a context $\Delta$ and a
substitution $\sigma$ from $\Gamma$ to $\Delta$, the extension of $\sigma$ by $a$ is the
substitution from $A :: \Gamma$ to $\Delta$ that sends the newest variable to $a$ and sends each
older variable $x$ of $\Gamma$ to $\sigma(x)$.
