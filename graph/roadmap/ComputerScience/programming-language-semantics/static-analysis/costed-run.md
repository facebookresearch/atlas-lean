# Costed Run

A finite execution of `Step`, retaining node choices and their operation charges.
The reflexive case charges the next emptiness test, so completed runs include the final test;
prefixes ending with a nonempty work-list are allowed and reserve their next test as well.
Initialization is not included.
