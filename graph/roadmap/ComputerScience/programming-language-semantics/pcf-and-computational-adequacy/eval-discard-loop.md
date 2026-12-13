# Call by name evaluates $(\lambda x.\,0)\,\Omega$ to $0$

With
$\Omega = \mathrm{fix}\,(\lambda x.\,x)$ at type nat, the closed term $(\lambda x.\,0)\,\Omega$
evaluates to $0$ in the call-by-name big-step semantics. The proof uses the single outer
call-by-name β-step, which needs no premise about the argument.
