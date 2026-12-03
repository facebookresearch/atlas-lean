# Freeze LTL formulas

Letters from `Letter` are atoms. Negation, conjunction, next and
until use the constructor conventions of `Cslib.LTL.Formula`. The freeze constructor binds the
register for its subformula and the check constructor reads the register, each at an attribute
from `Attr`. There is no primitive truth constant in this grammar (Decker and Thoma, §2).
