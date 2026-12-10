# Call by value never stops on $(\lambda x.\,0)\,\Omega$

With
$\Omega = \mathrm{fix}\,(\lambda x.\,x)$ at type nat, every closed term reached from
$(\lambda x.\,0)\,\Omega$ by call-by-value reduction takes another call-by-value step.
